# Source and attribution

FiveProjection.lean adapts the projection proof from the [Noperts project](https://github.com/tom7/noperts/tree/7d770ffc1dd2fe1b2da067a1da727fbad4dda228) by Tom 7 and contributors. The upstream project describes its use of AI assistance in its README.

- Original file [proof/MinimalityExtra/TarskiSeidenberg.lean](https://github.com/tom7/noperts/blob/7d770ffc1dd2fe1b2da067a1da727fbad4dda228/proof/MinimalityExtra/TarskiSeidenberg.lean)
- Pinned revision `7d770ffc1dd2fe1b2da067a1da727fbad4dda228`
- License [Apache License 2.0 for the proof directory](https://github.com/tom7/noperts/blob/7d770ffc1dd2fe1b2da067a1da727fbad4dda228/proof/LICENSE), also included in LICENSE. The [upstream license section](https://github.com/tom7/noperts/tree/7d770ffc1dd2fe1b2da067a1da727fbad4dda228#license) distinguishes the Lean development from the C++ search code. No search code is included.

We retained the portion through existential elimination over a finite coordinate block, selected narrower Mathlib imports, changed the namespace to FiveProjection and edited the overview. The file header records the adaptation. FiveRates uses these lemmas to project semialgebraic sets. Challenge imports Mathlib directly and is independent of this implementation.

An earlier private prototype tested a different projection implementation from [Ji Ho Bae’s submission](https://github.com/jbaelaw/tarski-seidenberg-lean-20261011/tree/994053f73b57405cff423f7efb9406aa71e5b321). That projection library was removed. It is neither bundled nor required to build this version.

Lean and the dependencies pinned in lake-manifest.json are distributed separately under their own terms.
