# Filters leave pure states pure

Alastair Hewitt (antÉ – Institute for Research in Anticipatory Systems), version 1.1, in preparation.

This repository holds the paper and the script that accompanies it:

- `chain_law_pure_states.tex`: the LaTeX source, a single file in the class `amsart` with no external figures;
- `chain_law_pure_states.pdf`: the compiled paper;
- `anc/`: the ancillary script and its recorded runs; `anc/README.txt` says what the script checks, maps the statements of the paper to it, and gives the commands;
- `sn/`: the same paper in the Springer Nature journal template, generated from the source by `sn/make_sn.py`; `sn/README.md` explains how.

A filter lets a state pass with some probability and may change it. In quantum theory, what a filter leaves of a pure state is pure. The paper shows that this need not be assumed. Let the states form a compact convex set of finite dimension, let every pure state have a filter in the sense of Alfsen and Shultz, and let the transition probabilities of the pure states be symmetric. Then what the filters leave of a pure state is pure, and the set is the state space of a Euclidean Jordan algebra. In the theorem of Alfsen and Shultz the purity is a further assumption, and since the work of Araki in 1980 it has been open whether it is needed. The result holds in infinite dimension, too, under a condition of compactness that the density operators satisfy; without it the purity can fail. Filters and a self-dual cone alone are not enough. Conversely, if every pure state has a filter and the filters leave pure states pure, the probabilities of two filters in a row multiply (the chain law), and by an earlier paper the transition probabilities are then symmetric, unless an irreducible part of the set has rank two. The paper also shows that a self-dual cone of finite dimension in which every vector is a combination of orthonormal vectors of the cone with a fixed sum is the cone of squares of a Euclidean Jordan algebra. This answers a question of Niestegge.

The companion papers are *Transition probabilities with the chain law fix the scalars of a Hermitian space*, version 2.2 ([ajhewitt/chain-law-hermitian](https://github.com/ajhewitt/chain-law-hermitian), [doi:10.5281/zenodo.25033266](https://doi.org/10.5281/zenodo.25033266)), *Transition probabilities on orthocomplemented projective planes*, version 2.2 ([ajhewitt/chain-law-planes](https://github.com/ajhewitt/chain-law-planes), [doi:10.5281/zenodo.25033319](https://doi.org/10.5281/zenodo.25033319)), and *Quantum kinematics from sequences of answers*, version 1.0 ([ajhewitt/chain-law-kinematics](https://github.com/ajhewitt/chain-law-kinematics), [doi:10.5281/zenodo.25580797](https://doi.org/10.5281/zenodo.25580797)). The paper cites them by the numbers of those versions.

## Running the check

The script checks lemmas, formulas and examples of the paper, mostly on random data; it does not test the proofs. It needs Python 3 and only the standard library, and all arithmetic is exact:

```
cd anc
python3 -I -B filters_check.py
python3 -I -B filters_check.py --mutate
```

The script ends by reporting whether its checks passed, and `anc/filters_check_run.txt` holds the recorded runs.

## Building the PDF

Run `pdflatex chain_law_pure_states.tex` three times, for the references. The source uses the class `amsart` and the packages `fontenc`, `inputenc`, `lmodern`, `amsmath`, `amssymb`, `amsthm`, `geometry` and `hyperref`, all part of the standard LaTeX distributions.

## Versions

This is version 1.1, in preparation; the current release is version 1.0. [`CHANGES.md`](CHANGES.md) lists the changes between versions. Each release is archived on Zenodo, where [doi:10.5281/zenodo.25702842](https://doi.org/10.5281/zenodo.25702842) refers to all versions.

## Licence

The paper and the script are licensed under the [Creative Commons Attribution 4.0 International licence](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0); see [`LICENSE.md`](LICENSE.md).

The class file `sn/sn-jnl.cls` is Springer Nature's and is distributed under the LaTeX Project Public License 1.3c; it is not covered by this licence.

## Contact

Alastair Hewitt, hewitt@ante.institute, ORCID [0009-0005-0373-993X](https://orcid.org/0009-0005-0373-993X).
