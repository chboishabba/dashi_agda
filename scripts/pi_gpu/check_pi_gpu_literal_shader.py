#!/usr/bin/env python3
"""Restricted source translation for scalar GLSL referee (not SPIR-V execution)."""
import argparse
import pathlib
import re
import subprocess
import tempfile

SHADERS = ('limb_ntt_reverse_u32', 'limb_ntt_butterfly_u32',
           'limb_ntt_product_u32', 'limb_ntt_crt_group_u32',
           'limb_carry_init_u32', 'limb_carry_scan_u32',
           'limb_carry_emit_u32', 'limb_carry_offset_u32', 'limb_refusal_u32')

def translate(path):
    # Fail closed on unsupported declarations. Only these scalar kernels
    # are covered; workgroup barriers/shared-memory block scan are not.
    text = path.read_text()
    text = re.sub(r'//[^\n]*', '', text)
    text, count = re.subn(r'^#version 450\s*', '', text)
    assert count == 1
    text, count = re.subn(r'layout\(local_size_x=64\) in;', '', text)
    assert count == 1
    text = re.sub(r'layout\(std430,set=0,binding=\d+\)\s+(?:readonly |writeonly )?buffer \w+\s*\{\s*(uint|uvec[24]) (\w+)\[\];\s*\};',
                  r'std::vector<\1> \2;', text)
    text = re.sub(r'layout\(std430,set=0,binding=1\) buffer Status \{ uint refusal; \};', 'uint refusal;', text)
    text, count = re.subn(r'layout\(push_constant\) uniform PC\s*\{([^{}]*)\}\s*pc;', r'struct PC {\1} pc;', text)
    assert count == 1
    text, count = re.subn(r'void main\(\)', 'void invoke()', text)
    assert count == 1
    text = text.replace('inout uint ', 'uint& ')
    assert not re.search(r'\b(layout|buffer|uniform|shared|barrier|inout|out)\b', text)
    return f'namespace {path.stem} {{\n{text}\n}}\n'

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cxx', default='g++')
    a = p.parse_args()
    root = pathlib.Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='p9-literal-shader-') as d:
        d = pathlib.Path(d)
        (d/'literal_shaders.hpp').write_text(''.join(translate(root/(s+'.comp')) for s in SHADERS))
        subprocess.run([a.cxx, '-O2', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                        '-Wno-unused-variable', '-Wno-unused-but-set-variable', '-I'+str(d),
                        str(root/'check_pi_gpu_literal_shader.cpp'), '-lgmpxx', '-lgmp',
                        '-o', str(d/'check')], check=True, timeout=90)
        subprocess.run([str(d/'check')], check=True, timeout=90)

if __name__ == '__main__': main()
