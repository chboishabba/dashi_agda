#!/usr/bin/env python3
"""Run the exact block shader statements with synchronous barrier phases."""
import pathlib
import re
import subprocess
import tempfile
from check_pi_gpu_literal_shader import translate


def block_source(path):
    text = re.sub(r'//[^\n]*', '', path.read_text())
    text = re.sub(r'\s+', '', text)
    prefix = ('#version450layout(local_size_x=256)in;'
              'layout(std430,set=0,binding=0)readonlybufferIn{uvec4source[];};'
              'layout(std430,set=0,binding=1)writeonlybufferOut{uvec4localPrefix[];};'
              'layout(std430,set=0,binding=2)writeonlybufferSummary{uvec4blockSummary[];};'
              'layout(push_constant)uniformPC{uintn;}pc;shared uvec4sh[256];').replace(' ', '')
    body = ('voidmain(){uinti=gl_GlobalInvocationID.x,l=gl_LocalInvocationID.x;'
            'sh[l]=i<pc.n?source[i]:uvec4(0u,0u,1u,2u);barrier();'
            'for(uints=1u;s<256u;s*=2u){uvec4v=sh[l];'
            'if(l>=s)v=compose(v,sh[l-s]);barrier();sh[l]=v;barrier();}'
            'if(i<pc.n)localPrefix[i]=sh[l];'
            'if(i<pc.n&&(l==255u||i==pc.n-1u))blockSummary[gl_WorkGroupID.x]=sh[l];}')
    compose = 'uvec4compose(uvec4f,uvec4g){returnuvec4(f.x,f[1u+g.y],f[1u+g.z],f[1u+g.w]);}'
    if text != prefix + compose + body:
        raise ValueError('unsupported block shader: re-audit barrier phases')
    return 'uvec4 compose(uvec4 f,uvec4 g){return uvec4(f.x,f[1u+g.y],f[1u+g.z],f[1u+g.w]);}\n'


def main():
    root = pathlib.Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='p9-hierarchy-') as d:
        d = pathlib.Path(d)
        (d/'hierarchy_shaders.hpp').write_text(block_source(root/'limb_carry_block_u32.comp') +
            ''.join(translate(root/(name+'.comp')) for name in ('limb_carry_offset_u32','limb_carry_init_u32','limb_carry_emit_u32','limb_carry_emit_blocks_u32')))
        subprocess.run(['g++','-O2','-std=c++17','-Wall','-Wextra','-Werror','-Wno-unused-but-set-variable',
                        '-I'+str(d),str(root/'check_pi_gpu_literal_hierarchy.cpp'),'-o',str(d/'check')],check=True,timeout=90)
        subprocess.run([str(d/'check')],check=True,timeout=90)

if __name__ == '__main__': main()
