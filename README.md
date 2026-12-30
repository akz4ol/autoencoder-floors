# Exact Error Floors for Autoencoders on Closed Manifolds, and Five Linear Features for Rotations

**[Read the preprint (PDF)](preprint.pdf)** · [Preprint DOI, version 2](https://doi.org/10.5281/zenodo.25800105) · [All versions](https://doi.org/10.5281/zenodo.25750240) · [Software DOI](https://doi.org/10.5281/zenodo.25765346)

**Anup Kumar** · [ORCID 0009-0006-0409-2784](https://orcid.org/0009-0006-0409-2784) · [Google Scholar](https://scholar.google.com/citations?user=2La1zGoAAAAJ) · [Research homepage](https://akz4ol.github.io/research/)

An autoencoder squeezes data into a few numbers and then rebuilds it. If the data lie on a closed shape such as a circle, a sphere or the set of rotations, and the code has only as many dimensions as the shape, some point must be rebuilt badly. The paper computes how badly.

## Start with a concrete example

Points on a circle, coded by one number. Suppose that encoding and decoding stretches distances by a factor of at most 3. Then some point $y$ is sent to the opposite side, and every point closer than $180^\circ/(3+1)=45^\circ$ to $y$ comes back wrong. The error at angle $t$ from $y$ is at least $180^\circ-4t$. One explicit autoencoder has exactly this error at every point, and the same holds on spheres of every dimension.

## Five numbers for a rotation

The five combinations

$$r_{31},\quad r_{11}-r_{22},\quad r_{12}+r_{21},\quad r_{22}-r_{23},\quad r_{13}+r_{21}-r_{22}$$

of the entries of a $3\times3$ rotation matrix determine the rotation. Four features can never be enough. Five is the minimum, but six features tolerate noise better. The paper measures the difference.

## Check the proofs

You need `elan` (https://github.com/leanprover/elan), `git` and an internet connection. In this folder:

    lake exe cache get      # downloads compiled Mathlib files
    lake build              # checks all proofs
    lake env lean AxiomCheck.lean

The last command must reproduce `expected/axioms.txt`. It lists only `propext`, `Classical.choice` and `Quot.sound` for every theorem.
Appendix A of the [paper](preprint.pdf) compares the hypotheses in Lean with those in the paper.
Without the first command, `lake build` also compiles the needed parts of Mathlib, which takes hours on a small computer.

| Theorem | File | Statement |
|---|---|---|
| `floor_of_contractible`, `floor_of_not_homotopic`, `failure_ball` | `Manifold.lean` | the error floor for a homotopy radius |
| `circle_floor`, `circle_attained` | `Circle.lean`, `CircleExact.lean` | the floor on circles and an autoencoder that attains it |
| `sphere_floor` | `Sphere.lean` | the floor on spheres; "the sphere is not contractible" is a hypothesis |
| `sphere_attained` | `SphereExact.lean` | an autoencoder with latent space `ℝ^m` that attains the floor on `S^m`, for every `m` |
| `scalar_latent_law`, `closed_curve_no_cut` | `BadSet.lean` | size of the failure set for closed curves |
| `feat_injOn` | `Rotation.lean` | five linear features are injective on SO(3) |
| `collapse_real`, `approx_collapse` | `Dynamics.lean` | collapse of scalar latent dynamics |

The paper lists what is proved there but not in Lean.

## Run the experiments

The scripts need Python 3 with numpy and scipy; `autoencoder_floor.py`, `figure.py` and `pose_regression.py` also need torch, and `figure.py` needs matplotlib.
They write to the current folder. `search/output/` holds the output used in the paper.

- `search/autoencoder_floor.py`: trains the 30 networks (about 4 minutes); `search/figure.py` then draws Figure 1
- `search/rotation_codes.py`: margins, Table 1 and the test of random maps
- `search/pose_regression.py`: trains the 50 networks of Table 2 (about 11 minutes)
- `search/extremal_map.py`: numerical check of Theorem 7
- `search/integer_search.py`: the search that found the five features
- `search/margin_climb.py`: the hill climb for the optimised code `search/output/best5.csv` (about 12 minutes)

A quick check from scratch, about 10 seconds with only numpy, from this folder:

    python3 search/extremal_map.py | diff - expected/extremal_map.txt

The second column of numbers in each line is `K`. The largest Lipschitz ratio must not exceed `K` beyond rounding. The last
digits of the error column can differ between computers.

Some searches stop after a fixed time, so their results depend on the computer.

`sh verify.sh` runs the Lean build, compares the axioms and runs the quick Python check.

## Questions and corrections

Please [open an issue](https://github.com/akz4ol/autoencoder-floors/issues) with a counterexample, a gap in a proof on paper, or earlier work that contains one of the results. Version 2 of the paper credits [Hopf's 1940 paper](https://ngzh.ch/wp-content/uploads/2024/08/85BB32_31.pdf) on Euclidean models of projective spaces, whose six quadratic forms give a linear code for rotations with six features. The theorems, the proofs and the Lean code are the same as in version 1.

## AI assistance

The mathematics, the Lean code, the programs and the text were produced by Claude, an AI model by Anthropic, at the request of the author. The results are not peer reviewed. The paper lists the results that are proved on paper only.

## Citation and licences

Kumar, Anup (2026). *Exact Error Floors for Autoencoders on Closed Manifolds, and Five Linear Features for Rotations* (2.0.0). Zenodo. [doi:10.5281/zenodo.25800105](https://doi.org/10.5281/zenodo.25800105).

The manuscript (`preprint.pdf`, `paper/`) is © 2026 Anup Kumar, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Everything else is licensed under the [Apache License 2.0](LICENSE) and has its own [software DOI](https://doi.org/10.5281/zenodo.25765346).
