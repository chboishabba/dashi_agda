#!/usr/bin/env python3
"""Assembly checks on recorded P88 central components, not fresh vertices."""
import copy
import json
from pathlib import Path
import tempfile
from ym_marked_shell_receipts import OWNERS,PARTS,identity,record,assemble,write

def main():
    key=identity([0,0,0,0],[1,0,0,0,0,0],{n:'0'*64 for n in OWNERS})
    # P88 published split components, explicitly fixture fingerprints.
    rows={'tadpole0':(51.1666666666667,6.024576822916693,20.493055555555593,2.512044270833373),
          'tadpole2':(0,-.00732421875,0,-.002088758680556),
          'haar':(0,.515625,0,0),
          'forward':(-13.344791666666667,-2.495532423769568,-3.675266203703710,-1.066205579319645),
          'reverse':(-13.344791666666667,-2.285069792355604,-3.675266203703710,-.587744663922912),
          'same':(-27.85416666666665,-2.518079065393540,-13.152777777777775,-.755931712962996)}
    rec=[record(key,p,{n:dict(zip(((0,0),(2,0),(0,1),(2,1)),rows[n])) for n in names}) for p,names in PARTS.items()]
    out=assemble(rec);assert abs(out['pure_adjoint_p2_per_CA'][0]+.0941995807627524)<1e-12
    assert abs(out['pure_adjoint_p2_per_CA'][1]-.012944352551857078)<1e-12
    assert assemble(reversed(rec))==out
    with tempfile.TemporaryDirectory() as temp:
        path=Path(temp)/'out.json';write(path,out);assert json.loads(path.read_text())==out
    assert assemble(rec,key['owners'])==out
    try:assemble(rec,{n:'1'*64 for n in OWNERS})
    except ValueError:pass
    else:raise AssertionError('current source mismatch')
    count=6
    for mutate in ('missing','duplicate','node','weight','owner','nan','inventory','dimension'):
        bad=copy.deepcopy(rec)
        # identity objects are shared by the in-memory constructor; detach.
        bad[0]['identity']=copy.deepcopy(bad[0]['identity'])
        if mutate=='missing':bad.pop()
        elif mutate=='duplicate':bad[-1]=bad[0]
        elif mutate=='node':bad[0]['identity']['node'][0]=1
        elif mutate=='weight':bad[0]['identity']['weights'][0]=2
        elif mutate=='owner':bad[0]['identity']['owners'][OWNERS[0]]='1'*64
        elif mutate=='nan':bad[0]['terms']['tadpole0'][0]=float('nan')
        elif mutate=='inventory':bad[0]['terms']['haar']=[0]*6
        elif mutate=='dimension':bad[0]['terms']['tadpole0'].pop()
        try:assemble(bad)
        except (ValueError,ArithmeticError):count+=1
        else:raise AssertionError(mutate)
    print(count,'receipt assembly controls PASS (recorded P88 fixture)')
if __name__=='__main__':main()
