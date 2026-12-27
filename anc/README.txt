Ancillary files for
A. Hewitt, Filters leave pure states pure (2026).

The script's docstring gives the details.

  filters_check.py       checks lemmas, formulas and examples of the paper in exact arithmetic,
                         mostly on random data: on Hermitian matrices over Q, Q(i), the rational
                         quaternions and the rational octonions, on a ball and on a direct sum.
  filters_check_run.txt  the recorded output of the script, without and with --mutate.

Statement map

  Section 2.1, (F)                 A1.
  Lemma 4(b), equation (3.1)       A3.
  Lemma 5, the projections T_x     A2.
  Equation (3.2)                   A4.
  Lemma 6                          A5.
  Lemma 7                          B1: the lemma and the estimates in its proof, for a sequence of delta.
  Proposition 8                    C1: the inequality in the proof; C2: the proposition, by a rank.
  Section 5, equation (5.1)        C3.
  Theorem 1                        D1; D2: the parts of a pure state in the proof.
  Theorem 2                        D3: part (i) of the proof; D4: the product, which also tests (S); D5: the
                                   unit, the symmetry, the trace and the Jordan identity.
  Lemma 9                          D6; E1: P_G P_F = P_G.
  Section 2.2, equation (2.2)      E2.
  Lemma 10, equation (7.1)         E3.
  Section 9.1, the examples        H1: vectors, and forms that are 0 at x; the other forms are not checked. H2: 16 frames.
  Section 10, the examples         G1 to G6, for d = 4; equation (10.1) is G2. G7: the pillow, d = 3.
  Section 11, entropy              F1: the formula behind the unique spectra.
  Corollaries 3 and 11,
  Theorems 12 and 13,
  Lemmas 14 and 15                 not checked: the script runs on finite samples and tests no proof.

The script uses exact arithmetic and needs only the Python 3 standard library. It runs for about ten
seconds. Run it from this folder:

  python3 -I -B filters_check.py
  python3 -I -B filters_check.py --mutate

With --mutate it also runs sixteen altered versions of the claims it checks: (3.2) with half of the right
side, Lemma 6 for states that do not exclude one another, Lemma 7 with half of the distance, the
inequality in the proof of Proposition 8 with 1/4 in the place of 1/2, Proposition 8 for two states,
Theorem 1 for the sum of the two filters, |y_ij|^2 without its factor 2, part (i) of the proof of Theorem
2 with the wrong sign, Theorem 2 without P_x, the chain law for a G that is not in F, (7.1) for a y that b
does not exclude, two frames at the same angle in Section 9, the function h of Section 10 without its
factor, and in the example of that section the symmetry (S), the property (B) and Lemma 7. Each must be
detected; the recorded run includes this.
