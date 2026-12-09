"""Exact periodic grid identity; numerical phases are diagnostic only."""
from math import gcd, pi
from itertools import product


def canonical_node(node, denominator=1):
    node = tuple(node)
    if type(denominator) is not int or not 1 <= denominator <= 2**24:
        raise ValueError('positive integer denominator <= 2**24 required')
    if len(node) != 4 or any(type(x) is not int for x in node):
        raise ValueError('four integer numerators required')
    n = tuple((x + denominator) % (2*denominator) - denominator for x in node)
    g = gcd(denominator, *n)
    return tuple(x//g for x in n), denominator//g


def momentum(node, denominator=1):
    n, d = canonical_node(node, denominator)
    return tuple(pi*(x/d) for x in n)


def grid_nodes(M):
    if type(M) is not int or not 1 <= M <= 2**24:
        raise ValueError('positive integer grid side <= 2**24 required')
    for x in product(range(M), repeat=4):
        yield canonical_node(tuple(2*i for i in x), M)
