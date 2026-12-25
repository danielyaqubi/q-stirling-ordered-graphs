# q-Stirling numbers of ordered graphs

Verification code for the paper

> D. Yaqubi and M. Mirzavaziri, *q-Stirling numbers of ordered graphs* (2026).

For a graph whose vertices are linearly ordered, the paper studies the polynomial

    c_q(G,<;x) = sum of x^cyc(s) * q^iota(s)

over all permutations `s` that fix every vertex or move it to a neighbour. Here `iota` is
computed from the inversions of the word obtained by writing the cycles of `s` one after another.

## Files

| File | Content |
|---|---|
| `verify.py` | checks the statements of the paper for small graphs |
| `results.txt` | the output of `python3 verify.py` |
| `CITATION.cff` | citation data |
| `LICENSE` | MIT License |

## Running the checks

Python 3.8 or newer is enough; no packages are needed.

    python3 verify.py          # all checks
    python3 verify.py --fast   # smaller ranges

Every line of the output names a statement of the paper and ends with `OK` or `FAILED`.
The computations are exact: integers and fractions only, with Sturm sequences for real zeros.
They cover small cases and do not replace the proofs in the paper. The data quoted after
Theorem 5.2 and in Section 8 come from this program.

## License

MIT, see `LICENSE`.
