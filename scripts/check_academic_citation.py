#!/usr/bin/env python3
"""Independent candidate-occurrence oracle; never a citation-support decision."""
import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path


def sha(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def groups(text):
    depth = 0
    start = item = 0
    items = []
    out = []
    incomplete = False
    for i, c in enumerate(text):
        if c == '(':
            if depth == 0:
                start, item, items = i, i + 1, []
            depth += 1
        elif c == ';' and depth == 1:
            items.append((item, i))
            item = i + 1
        elif c == ')' and depth == 0:
            incomplete = True
        elif c == ')':
            depth -= 1
            if not depth:
                out.append((start, i + 1, items + [(item, i)]))
    return out, incomplete or bool(depth)


def oracle(text):
    stack, spans, semicolons = [], [], []
    incomplete = False
    for i, char in enumerate(text):
        if char == '(':
            stack.append(i)
        elif char == ';' and len(stack) == 1:
            semicolons.append(i)
        elif char == ')':
            if not stack:
                incomplete = True
                continue
            start = stack.pop()
            if not stack:
                cuts = [start, *[s for s in semicolons if start < s < i], i]
                spans.append((start, i + 1, [(a+1, b) for a, b in zip(cuts, cuts[1:])]))
    return spans, incomplete or bool(stack)


def normalized(text):
    return ' '.join(text.split())


def scan(text, aliases):
    occurrences = []
    blocks, incomplete = groups(text)
    for a, b, items in blocks:
        for i, j in items:
            while i < j and text[i].isspace():
                i += 1
            while i < j and text[j-1].isspace():
                j -= 1
            if i != j:
                literal = text[i:j]
                occurrences.append((i, j, a, b, literal, sorted(aliases.get(normalized(literal), []))))
    return occurrences, incomplete


def run(pdf, output):
    import fitz
    data = pdf.read_bytes()
    original = hashlib.sha256(data).hexdigest()
    assert original == '00f44527552698a3c1e0938613f0f0fd1573469fbf8290aa9db512af9c57f174'
    with fitz.open(pdf) as doc:
        pages = [p.get_text() for p in doc]
    canonical = '\f'.join(pages)
    offsets = list(itertools.accumulate([0] + [len(t)+1 for t in pages[:-1]]))
    # Explicitly inspected bibliography entries; bounded scope, not complete bibliography.
    specs = [
        ('Bhatt & Joshi, 2025', 21, 'Bhatt, H. B.,', 'Biggs, J.'),
        ('Cham, 2021', 21, 'Cham, H.', 'Christensen, M.'),
        ('Dyment & Downing, 2020', 21, 'Dyment, J. E., & Downing', None),
        ('Eady et al., 2021', 22, 'Eady, M.,', 'Eun, B.'),
        ('Gore & Miller, 2024', 22, 'Gore, J.,', 'Hall, A.'),
        ('Nazari & Seyri, 2023', 22, 'Nazari, M.,', 'Pelliccione, L.'),
        ('Pelliccione et al., 2019', 22, 'Pelliccione, L.', None),
        ('Seery et al., 2021', 23, 'Seery, K.,', 'Tappan, M.'),
    ]
    aliases = {}
    entries = []
    for alias, page, first, next_entry in specs:
        t = pages[page-1]
        a = t.index(first)
        b = t.index(next_entry, a+1) if next_entry else len(t)
        entry = f'pdf-page-{page}:chars-{a}-{b}'
        aliases.setdefault(alias, []).append(entry)
        entries.append(dict(alias=alias, pdf_page=page, start=a, end=b, sha256=sha(t[a:b]),
                            global_start=offsets[page-1]+a, global_end=offsets[page-1]+b, entry_ref=entry))
    rows, counts, incomplete_pages = [], Counter(), []
    # PDF pages 2–20, with reference list removed from last page.
    for idx in range(1,20):
        t = pages[idx]
        if idx == 19:
            t = t[:t.index('References')]
        observed, incomplete = scan(t, aliases)
        if incomplete:
            incomplete_pages.append(idx+1)
        for i,j,a,b,literal,refs in observed:
            assert canonical[offsets[idx]+i:offsets[idx]+j] == literal
            assert a < i < j < b
            counts['items'] += 1
            counts['matched' if refs else 'unclassified_items'] += 1
            if refs:
                assert len(refs) == 1
                counts[normalized(literal)] += 1
                rows.append(dict(pdf_page=idx+1, start=i, end=j, global_start=offsets[idx]+i,
                                 global_end=offsets[idx]+j, group_start=a, group_end=b,
                                 alias=normalized(literal), literal_sha256=sha(literal), entry_refs=refs))
    assert all(counts[alias] > 0 for alias in aliases)
    assert sum(counts[alias] for alias in aliases) == len(rows)
    assert counts['items'] == counts['matched'] + counts['unclassified_items']
    assert any(a['pdf_page']==b['pdf_page'] and a['group_start']==b['group_start'] and a!=b
               for a,b in itertools.combinations(rows, 2))
    # Independent stack oracle, all short sequences including malformed inputs.
    cases=0
    for n in range(8):
        for chars in itertools.product('();a', repeat=n):
            text=''.join(chars)
            assert groups(text)==oracle(text), repr(text)
            cases+=1
    # Ambiguity and non-citation are not support outcomes.
    test,_=scan('é (A, 2020; B, 2020) (other)', {'A, 2020':['r1','r2']})
    assert test[0][5]==['r1','r2'] and test[1][5]==[] and test[2][5]==[]
    assert test[0][0]==3
    payload=dict(source='Getenet, Burke, Fanshawe & Brown (2026)', doi='10.1080/01587919.2026.2669288',
                 pdf_sha256=original, extractor=f'PyMuPDF {fitz.VersionBind} page.get_text(); form-feed join; Unicode scalar offsets',
                 canonical_text_sha256=sha(canonical), selected_entries=entries, matched_occurrences=rows,
                 counts=dict(counts), incomplete_pages=incomplete_pages, exhaustive_short_sequence_cases=cases,
                 scope='eight manually declared bibliography aliases; lexical candidates only, no support or review admission')
    output.write_text(json.dumps(payload, indent=2, ensure_ascii=False)+'\n', encoding='utf-8')
    print(json.dumps({k:payload[k] for k in ['canonical_text_sha256','counts','incomplete_pages','exhaustive_short_sequence_cases']},indent=2))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('pdf',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    run(args.pdf,args.output)
