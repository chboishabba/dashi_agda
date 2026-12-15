"""Consumer-relative source basis selection for the existing FM receiver.
No block is discarded, and a selected block never changes basis mid-solve.
"""
from check_monic_fm_packet_persistent import PacketCoordinates
from check_monic_fm_persistent import tidy, axpy


class AdaptiveCoordinates(PacketCoordinates):
    def __init__(self,mod,charts):
        super().__init__(mod,charts)
        self.modes={};self.adaptive=True
        self.native_selected=0;self.packet_selected=0
        self.first_touch_saved=0;self.first_touch_saved_vs_packet=0

    def lock(self,a,mode):
        if a is None:return
        if a in self.modes:
            if self.modes[a]!=mode:raise ValueError('inconsistent retained block basis')
            return
        if mode=='packet' and not self.block(a):raise ValueError('invalid retained packet block')
        self.modes[a]=mode
        if mode=='raw':self.native_selected+=1
        else:self.packet_selected+=1

    def can_fuse(self,a):return self.modes.get(a)=='packet'

    def layout(self,key):
        a=self.anchor(key)
        if self.can_fuse(a):return super().layout(key)
        if self.representative(key)!=(key,1):raise ValueError('noncanonical odd coordinate')
        return {('raw',key):1}

    def row(self,row):
        """Select from the entire acquired block, not its individual terms."""
        groups={};out={}
        for k,v in tidy(row,self.m).items():
            if self.representative(k)!=(k,1):raise ValueError('noncanonical odd coordinate')
            a=self.anchor(k)
            if a is None:out[('raw',k)]=v
            else:groups.setdefault(a,{})[k]=v
        for a,F in groups.items():
            mode=self.modes.get(a)
            if mode=='raw':out.update({('raw',k):v for k,v in F.items()});continue
            B=self.block(a);V={}
            if B:
                for k,v in F.items():V=axpy(V,B[k],v,self.m)
            if mode is None:
                mode='packet' if B and len(V)<len(F) else 'raw'
                self.lock(a,mode)
                if mode=='packet':self.first_touch_saved+=len(F)-len(V)
                elif B:self.first_touch_saved_vs_packet+=len(V)-len(F)
            if mode=='packet':out.update(V)
            else:out.update({('raw',k):v for k,v in F.items()})
        return out

    def restore(self,rows):
        """Recover immutable block choices from charged acquired equations.
        No original operator replay is needed merely to recover the basis.
        """
        for row,_ in rows:
            for key in row:
                if key[0]=='raw':
                    k=key[1]
                    if self.representative(k)!=(k,1):raise ValueError('invalid checkpoint native key')
                    self.lock(self.anchor(k),'raw')
                elif key[0]=='packet':
                    self.lock(key[1],'packet')
                    if not super().column(key):raise ValueError('invalid checkpoint packet key')
                else:raise ValueError('invalid checkpoint coordinate')

    def column(self,key):
        a=self.anchor(key[1]) if key[0]=='raw' else key[1]
        if a is not None and self.modes.get(a)!=key[0]:raise ValueError('unselected or conflicting block basis')
        return super().column(key)

    def report(self):
        return dict(native_selected=self.native_selected,packet_selected=self.packet_selected,
                    first_touch_saved=self.first_touch_saved,
                    first_touch_saved_vs_packet=self.first_touch_saved_vs_packet)
