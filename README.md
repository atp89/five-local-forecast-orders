# Five local forecast orders in two-dimensional Kolmogorov flow

How many extra messages distinguish short-time energy and enstrophy forecasts once Fourier magnitudes and two forcing-related scalars are known? The classification depends on the geometry of the fields that agree with the center. A cubic transfer can have fifth-order variation on the constraint surface. The highest-order example factors into pieces of orders three and two. Additional real triple readings can leave a cusp whose two coordinates satisfy s^p = t^q, giving fractional orders.

## Scope of the claim

On the square torus take positive viscosity, forcing −2 at each of (0,±4), integer m ≥ 12 and a real mean-zero initial field supported in the square of radius K. Evolution uses every integer mode. The known report gives all magnitudes and the real parts of the forced coefficient and its initial nonlinear convolution. Given the first, the latter is equivalent to knowing the real initial derivative. Each extra reading gives the real part of a Fourier triple with wavevectors summing to zero. Repeated and collinear inputs are allowed.

One codeword is a pair of paths. It must approximate both observables with coordinate error ≤ h³ throughout [h,2h]. The alphabet is minimized over all books for the matching initial data within Sobolev distance d of the center. The two positive scales may vary independently within one small rectangle. The coding model does not charge for evaluating a path or collecting a reading.

## Five compared statements

| Kolmogorov declaration | Meaning |
|---|---|
| localLaw | At each center and list, either the minimum is locally one and no real rate holds, or there is a unique rate r among all real exponents. It is rational, ≥ 1 and the cost is comparable to 1 + d^r/h. |
| freeBound | Without extra readings every such rate at every band belongs to {1,2,3,4,5}. |
| fixedBand | For each fixed K ≥ 4, every one of the five occurs and no other rate occurs. |
| augmented | Across finite bands, centers and finite lists the rates are precisely the rational numbers ≥ 1. This is a union over designs. |
| zeroCase | The zero initial condition realizes the constant alternative for every K and list. |

Read Challenge.lean first. Its five theorem bodies are intentional placeholders. Solution.lean proves each theorem through explicit equivalences between the readable protocol and internal definitions. These are separate module entry points. Never import both in the same Lean file.

The proof modules FiveBase, FivePDE and FiveModel implement the dynamics, observables and coding framework. FiveProjection supplies semialgebraic projection. FiveRates treats the power law. FiveDesign synthesizes additional measurements. FiveWitness, FiveGeometry and FiveRigidity prove sharpness, the phase-space alternatives and the unconditional ceiling. The accompanying manuscript FiveOrders_Palomar.pdf gives the analytic proof, including a differential version of the contact argument and a direct factorization of the sharp example. The exact proof terms need not follow these intermediate steps.

## Reproduction

From a clean checkout containing the projection module, use Linux with Lean 4.37.1, Lake and the dependencies pinned in lake-manifest.json. The two checks below should be run on separate clean copies for an independent Comparator build.

    lake exe cache get
    lake build

On a host supporting the required user and network namespaces, use the separate clean copy for the following command.

    lake comparator --config comparator.json --paranoid --json

Only propext, Classical.choice and Quot.sound are permitted. The solution uses no placeholder declarations. The project makes no claim about continuous encoders, typical flows, infinite initial Fourier support, nonzero sensor error, optimal list length or speedup of time integration.

## Additional checks

The Python scripts in checks/ are separate from the formal proof. Run them with Python 3 and SymPy installed.

    python3 checks/check_examples.py
    python3 checks/design_check.py
    python3 checks/exact.py
    python3 checks/quintic.py

They recompute low-order coefficients and the fifth-order identity, test rational designs using exact arithmetic, and exercise the support and incidence calculations. The design test also reverses signs deliberately to check that the identities fail as expected.

## Provenance

The short-time problem and coding perspective follow the author's earlier fixed-magnitude and noisy-report work cited in the paper. Their formal targets differ. The present results concern the radius order, prove both sides of the PDE communication law, and include a physical construction. Rational growth for a semialgebraic function is classical. The proposed research contributions are the sharp uniform restriction for this report, its attainment on a small square and the realization of prescribed rational rates.

The semialgebraic projection argument adapts a proof from Tom 7 and contributors in the Noperts repository. The Lean source is included under Apache-2.0. See THIRD_PARTY.md and formalization.yaml. Amos Poznanski directed the research. OpenAI Codex contributed extensively to mathematical development, Lean implementation, symbolic checks, manuscript preparation and self-review. No external referee review is claimed.

The license for this project is Apache-2.0. See LICENSE and THIRD_PARTY.md.
