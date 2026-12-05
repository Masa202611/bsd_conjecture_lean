"""Check the central modular symbol of 389a1 over the rationals.

At prime level N, the weight-two Manin symbols are represented by the bottom
rows (1, d) and (0, 1), up to projective equivalence modulo N. Every newform
period annihilates the two Manin relations and the Hecke relation T_2 - a_2.
If those rows span the symbol {0, infinity}, the central period vanishes.
"""

import argparse
from collections import Counter
from fractions import Fraction
from math import lcm


def add_multiple(target, source, scale=1):
    for key, coefficient in source.items():
        value = target.get(key, 0) + scale * coefficient
        if value:
            target[key] = value
        else:
            target.pop(key, None)


def projective_index(level, c, d):
    if c % level == 0:
        assert d % level != 0
        return level
    return (d * pow(c, -1, level)) % level


def path_from_infinity(level, numerator, denominator):
    """Decompose {infinity, numerator/denominator} by continued fractions."""
    if denominator == 0:
        return {}
    endpoint = Fraction(numerator, denominator)
    numerator, denominator = endpoint.numerator, endpoint.denominator
    path = Counter()
    previous_p, current_p = 0, 1
    previous_q, current_q = 1, 0
    while denominator:
        quotient, remainder = divmod(numerator, denominator)
        next_p = quotient * current_p + previous_p
        next_q = quotient * current_q + previous_q
        determinant = next_p * current_q - current_p * next_q
        assert abs(determinant) == 1
        index = projective_index(level, determinant * next_q, current_q)
        path[index] += 1
        previous_p, current_p = current_p, next_p
        previous_q, current_q = current_q, next_q
        numerator, denominator = denominator, remainder
    return path


def add_path(level, row, start, end):
    add_multiple(row, path_from_infinity(level, *end))
    add_multiple(row, path_from_infinity(level, *start), -1)


def manin_relations(level):
    for index in range(level + 1):
        c, d = (0, 1) if index == level else (1, index)
        yield Counter((index, projective_index(level, d, -c)))
        yield Counter((index, projective_index(level, d, -c - d),
                       projective_index(level, -c - d, c)))


def hecke_relations(level, prime, eigenvalue):
    assert level % prime != 0
    for index in range(level + 1):
        if index == level:
            a, c, b, d = 0, 1, 1, 0
        else:
            a, c, b, d = -1, index, 0, 1
        row = {}
        add_path(level, row, (prime * a, c), (prime * b, d))
        for shift in range(prime):
            add_path(level, row, (a + shift * c, prime * c), (b + shift * d, prime * d))
        add_multiple(row, {index: -eigenvalue})
        yield row


def reduce_row(row, basis):
    remainder = dict(row)
    witness = {}
    while remainder:
        pivot = min(remainder)
        if pivot not in basis:
            break
        vector, combination = basis[pivot]
        scale = remainder[pivot]
        add_multiple(remainder, vector, -scale)
        add_multiple(witness, combination, scale)
    return remainder, witness


def extend_basis(basis, relations, start, stop):
    for index in range(start, stop):
        remainder, witness = reduce_row(relations[index], basis)
        if remainder:
            pivot = min(remainder)
            lead = remainder[pivot]
            combination = {index: 1}
            add_multiple(combination, witness, -1)
            basis[pivot] = (
                {key: Fraction(value) / lead for key, value in remainder.items()},
                {key: Fraction(value) / lead for key, value in combination.items()},
            )


def winding_certificate(level, expected_dimension):
    manin = list(manin_relations(level))
    relations = manin + list(hecke_relations(level, prime=2, eigenvalue=-2))
    winding = {level: 1}
    basis = {}
    extend_basis(basis, relations, 0, len(manin))
    assert level + 1 - len(basis) == expected_dimension
    assert reduce_row(winding, basis)[0], "Manin relations alone killed the winding symbol"
    extend_basis(basis, relations, len(manin), len(relations))
    assert level + 1 - len(basis) == 2
    remainder, witness = reduce_row(winding, basis)

    # Check the certificate against the original integer rows independently
    # of the pivot normalization used to discover it.
    reconstructed = {}
    for index, coefficient in witness.items():
        add_multiple(reconstructed, relations[index], coefficient)
    add_multiple(reconstructed, remainder)
    assert reconstructed == winding
    return remainder, witness


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-witness", action="store_true",
                        help="print the integer weights for the Lean certificate")
    options = parser.parse_args()
    remainder, witness = winding_certificate(389, expected_dimension=65)
    assert not remainder
    if options.lean_witness:
        denominator = lcm(*(value.denominator for value in witness.values()))
        entries = [f"({index}, {value.numerator * (denominator // value.denominator)})"
                   for index, value in sorted(witness.items())]
        rows = [", ".join(entries[i:i + 7]) for i in range(0, len(entries), 7)]
        print(f"-- Multiplier of the winding symbol: {denominator}")
        print("[" + ",\n ".join(rows) + "]")
        return
    print(f"PASS: {len(witness)} rational relations express {{0, infinity}} at level 389")
    control, _ = winding_certificate(11, expected_dimension=3)
    assert control
    print("PASS: the same test leaves a nonzero winding symbol at level 11")


if __name__ == "__main__":
    main()
