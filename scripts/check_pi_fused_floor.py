"""Run from repo root with Python 3.9+, GMP, OpenSSL and g++. See Docs/proofs/TowerHornerPull.md."""
import argparse
import hashlib
import json
import statistics
import subprocess
import tempfile
from pathlib import Path

from check_pi_p0_consolidated_acceptance import EXPECTED, ROOT, SOURCES, SOURCE_GIT_BLOBS

def run(*args):
    return subprocess.check_output(args, text=True, cwd=ROOT, timeout=300).strip()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--large', action='store_true')
    args = parser.parse_args()
    flags = ['-std=c++17', '-O3']
    results = dict(compiler=run('g++','--version').splitlines()[0], flags=flags,
                   sources={}, rows=[], comparisons=[])
    with tempfile.TemporaryDirectory() as tmp:
        binaries = {}
        for mode, src in [('inplace', SOURCES['reuse']), ('fused', 'scripts/pi_fused_floor.cpp')]:
            data = (ROOT/src).read_bytes()
            blob = hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest()
            if mode == 'inplace' and blob != SOURCE_GIT_BLOBS['reuse']:
                raise ValueError('reference changed')
            results['sources'][src] = blob
            binaries[mode] = Path(tmp)/mode
            run('g++', *flags, src, '-lgmpxx','-lgmp','-lcrypto','-o',binaries[mode])

        def measure(mode,d):
            line = run(binaries[mode],str(d), *(['inplace','1'] if mode=='inplace' else [])).splitlines()[-1]
            fields = dict(x.split('=') for x in line.split()[1:])
            if fields['mode'] != mode or int(fields['digits']) != d:
                raise ValueError(line)
            return dict(fields, median_ms=float(fields['median_ms']), peak_rss_kib=int(fields['peak_rss_kib']))

        for bad in ['0','-1','10x','100000001','4294967296']:
            if subprocess.run([binaries['fused'],bad]).returncode != 2:
                raise ValueError(bad)
        for d in list(range(1,65))+[127,128,129,999,1024,4095,8193]:
            if measure('fused',d)['hash'] != measure('inplace',d)['hash']:
                raise ValueError(d)
        results['small_matches'] = 71
        for d, expected in EXPECTED.items():
            if d>10**6 and not args.large:
                continue
            times = {m:[] for m in binaries}
            for i in range(4 if d<=10**6 else 2):
                for m in list(binaries)[::(-1 if i%2 else 1)]:
                    row = measure(m,d)
                    if row['hash'] != expected:
                        raise ValueError(row)
                    results['rows'].append(row)
                    times[m].append(row['median_ms'])
            a,b = map(statistics.median,times.values())
            results['comparisons'].append(dict(digits=d, inplace_ms=a, fused_ms=b, ratio=a/b))
    print(json.dumps(results,indent=2))

if __name__ == '__main__':
    main()
