# A Complete Classification of Smooth Mather Quotients

[Preprint v1.2](paper.pdf) · [LaTeX](source/main.tex) · [Changes](CHANGELOG.md)

We classify the spaces that occur as Mather quotients of smooth autonomous Tonelli systems. A smooth example on a ten-dimensional torus has an interval quotient. For each fixed covering dimension bound, a single Riemannian metric realizes every nonempty compact metrizable space within that bound as the cohomology class varies.

**Project director and contact** · [Akram Younso](mailto:AkramYounso@protonmail.com)

AI agents developed the arguments and wrote the manuscript under Akram Younso’s direction. No human mathematical review is claimed.

## Verification

The [Lean supplement](lean/README.md) checks parts of the sampled cost and nested test arguments under explicit hypotheses. It does not formalize the classification.

## Rebuild the PDF

From the repository root, with Tectonic installed, run

~~~sh
cd source
tectonic main.tex
~~~

The output is `source/main.pdf`. The [source archive](source.zip) contains the same TeX files with main.tex at the archive root.

## Research support

We invite AI research laboratories to examine this work and its supporting arguments. Access to advanced models and computing resources would help us test the constructions, expand the formal proofs and pursue the remaining questions. To discuss support, please [contact Akram Younso](mailto:AkramYounso@protonmail.com).
