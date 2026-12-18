#!/usr/bin/env python3
"""Reproduce exact source coordinates; no review/admission is created."""
import hashlib
import json
import sys
from pathlib import Path
from collections import Counter
from itertools import product
import fitz


def verify(pdf, manifest):
    raw = Path(pdf).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == manifest['pdf_sha256']
    assert fitz.VersionBind == '1.26.7', 'Extraction version mismatch'
    doc = fitz.open(stream=raw, filetype='pdf')
    assert len(doc) == manifest['pdf_pages'] == 23
    page_text = [' '.join(p.get_text().replace('\u00ad', '').split()) for p in doc]
    assert manifest['doi'] in page_text[0]
    addresses = set()
    segments = 0
    for anchor in manifest['anchors']:
        address = anchor['part'], anchor['axis']
        assert address not in addresses
        addresses.add(address)
        slices = []
        for page, start, end in anchor['segments']:
            assert 1 <= page <= len(doc)
            assert 0 <= start < end <= len(page_text[page-1])
            slices.append(page_text[page-1][start:end])
            segments += 1
        assert hashlib.sha256('\n'.join(slices).encode()).hexdigest() == anchor['sha256'], anchor['id']
    assert len(addresses) == 20 and segments == 27
    # Published Table 2 (printed page 9), not unique-person joint data.
    assert sum((146, 126, 115, 101, 100, 26, 15)) == 584+45 == 629
    assert 885-584 == 301
    assert round(100*584/885, 2) == 65.99
    # Paper reports 65.98%; distinguish the source number from recomputation.
    assert '65.98%' in page_text[7]
    assert sum((23,20,18,16,16,4,2)) == 99
    # Original and enriched accounting ledgers; 0 unknown, 1 reported, 2 unmeasured.
    old = [tuple(map(int, s)) for s in (
        '1000000','0000000','0120000','0100000','1000000',
        '0000001','1100000','1100000','1001000','1000000',
        '1000000','1000000','0000000','0100000','0000000')]
    new = [list(row) for row in old]
    for p,a in ((1,0),(12,0),(12,6),(11,1)):
        assert new[p][a] == 0
        new[p][a] = 1
    new = list(map(tuple,new))
    assert Counter(v for row in old for v in row) == {0:89,1:15,2:1}
    assert Counter(v for row in new for v in row) == {0:85,1:19,2:1}
    for table, expected in ((old,(7,6)),(new,(8,6))):
        columns = list(zip(*table))
        assert (len(set(table)), len(set(columns))) == expected
        for i,j,k,l in product(range(15),range(15),range(7),range(7)):
            if table[i] == table[j] and columns[k] == columns[l]:
                assert table[i][k] == table[j][l]
    assert old[1] == old[14] and new[1] != new[14]
    assert list(zip(*new))[4] == list(zip(*new))[5]
    print('PASS: exact PDF identity, 20 addresses, 27 anchored segments')
    print('PASS: 105 baseline and enriched accounting cells; 22,050 joint-class checks')
    print('PASS: 7x6 -> 8x6 classes; scoped missingness remains')
    print('Source arithmetic: 65.98% reported, 65.99% rounded recomputation; 99% displayed component sum')

    # Exact address update isolation using a synthetic receipt sentinel.
    # This is not a real reviewed observation or a dependency-closure proof.
    parts = ('originalQuestions','socialConstructivistTheory','eligiblePopulationAndSampling',
             'openResponseInstrument','codingAndThematicMethod','researcherPositionality',
             'autonomyAndFlexibility','accessibleResources','communityAndInteraction',
             'scaffoldingAndGuidance','selfOrganisation','negativeAndOutlierResponses',
             'boundedOriginalInterpretation','unobservedAndExcludedPositions','researcherRecomposition')
    axes = ('pedagogyAndLearning','participantVoice','effectiveDisabilityAccess',
            'consequentialDecisionAuthority','materialEcologicalBurden',
            'temporalInstitutionalDurability','researcherEpistemicPosition')
    addresses = list(product(parts,axes))
    checks = 0
    targets = 0
    for anchor in manifest['anchors']:
        if anchor['id'] == 'demographics':
            continue
        target = anchor['part'],anchor['axis']
        before = dict(zip(addresses,range(len(addresses))))
        after = {a: ('synthetic receipt sentinel' if a == target else v)
                 for a,v in before.items()}
        for address in addresses:
            assert (before[address] != after[address]) == (address == target)
            checks += 1
        targets += 1
    assert checks == 1995 and targets == 19
    print('PASS: 19 eligible anchors x 105 address writes; 1,995 synthetic controls')

if __name__ == '__main__':
    verify(sys.argv[1], json.loads(Path(sys.argv[2]).read_text()))
