"""Audit public X369 summary fields. See Docs/proofs/TowerHornerPull.md.
An accounting check only. No inference about hardware or model quality.
"""
from math import isfinite, isclose
import json
import sys


def require(test, why):
    if not test:
        raise ValueError(why)


def rate(count, duration, scale, recorded=None):
    require(type(count) is int and count>0, 'count')
    require(type(duration) in (int,float) and isfinite(duration) and duration>0, 'time')
    value = count*scale/duration
    if recorded is not None:
        require(isclose(value, recorded, rel_tol=1e-8), 'rate mismatch')
    return value


def audit(row):
    schema = row['schema']
    if schema == 'x369.compositional-train.v1':
        n = row['trained_transitions']
        return dict(transitions=n, transitions_per_second=dict(
            gpu_only=rate(n,row['gpu_train_ms'],1000,row['gpu_train_tok_per_s']),
            wall=rate(n,row['train_wall_seconds'],1)))
    if schema == 'x369.scaled-shards-campaign.v4':
        gen = row['gpu_generation']
        return dict(generated_tokens_per_second=rate(gen['batch']*gen['steps'],
                    gen['gpu_ms'],1000,gen['tok_per_s']))
    if schema == 'x369.resident-h45-campaign.v1':
        gen = row['h48_gen']
        n = row['transitions']
        require(row['active_seconds'] <= row['wall_seconds'], 'active exceeds wall')
        return dict(transitions=n, transitions_per_second={
            k: rate(n,row[field],scale,row[k+'_transitions_per_second'])
            for k,field,scale in [('gpu_only','gpu_submit_to_fence_ms',1000),
                                  ('active','active_seconds',1),('wall','wall_seconds',1)]},
            generated_tokens_per_second=rate(gen['gen_tokens'],gen['submit_to_fence_ms'],
                                              1000,gen['gen_tok_per_s']))
    require(row.get('schema') == 'x369.resident-token-campaign.v1', 'wrong campaign')
    for k in ('start_window', 'end_window', 'new_windows', 'new_transitions'):
        require(type(row[k]) is int and row[k] >= 0, k)
    w, t = row['new_windows'], row['new_transitions']
    require(row['end_window']-row['start_window'] == w > 0, 'window interval')
    require(w <= t <= 2*w, 'one or two transitions per window')
    rates = {}
    for key, field, scale in [('gpu_only','gpu_submit_to_fence_ms',1000),
                              ('active','active_seconds',1), ('wall','wall_seconds',1)]:
        duration = row[field]
        require(type(duration) in (int, float) and isfinite(duration) and duration>0, field)
        r = t*scale/duration
        recorded = row[key+'_transitions_per_second']
        require(type(recorded) in (int,float) and isfinite(recorded)
                and isclose(r,recorded,rel_tol=1e-8), 'rate mismatch '+key)
        rates[key] = r
    require(row['active_seconds'] <= row['wall_seconds'], 'active exceeds wall')
    return dict(transitions=t, windows=w, transitions_per_second=rates,
                verification_record_present=row.get('verify') is not None,
                generated_tokens_per_second=None, scaling_law=None)


def controls():
    x = dict(schema='x369.resident-token-campaign.v1', start_window=4, end_window=7,
             new_windows=3, new_transitions=5, gpu_submit_to_fence_ms=5,
             active_seconds=1, wall_seconds=2, gpu_only_transitions_per_second=1000,
             active_transitions_per_second=5, wall_transitions_per_second=2.5)
    require(audit(x)['transitions_per_second']['wall'] == 2.5, 'wall control')
    for k,v in [('new_transitions', 7), ('end_window', 8), ('wall_seconds', 0),
                ('gpu_only_transitions_per_second', 1e6), ('active_seconds', float('nan'))]:
        try:
            audit(dict(x, **{k:v}))
        except ValueError:
            continue
        raise AssertionError(k)


if __name__ == '__main__':
    controls()
    for path in sys.argv[1:]:
        with open(path) as f:
            print(json.dumps(audit(json.load(f)), sort_keys=True))
    if not sys.argv[1:]:
        print('Synthetic accounting controls passed. No hardware receipt supplied.')
