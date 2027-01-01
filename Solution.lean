module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import FiveRigidity
/-! # Five local forecast orders in two-dimensional Kolmogorov flow

The initial square is finite. The differential equation below evolves every
integer wavevector. Time, radius and error are real, and the same index
predicts both observables throughout the requested interval.
-/
@[expose] public section
noncomputable section
namespace Kolmogorov
open Set
open scoped ComplexConjugate Classical

/-- An integer Fourier mode on the square torus. -/
abbrev Wave := ℤ × ℤ
/-- Vorticity coefficients, without a projection of the evolution. -/
abbrev Field := Wave → ℂ
/-- Each extra reading is specified by two input wavevectors. -/
abbrev ListJ := Finset (Wave × Wave)
/-- Squared Euclidean frequency. -/
def freq (p : Wave) : ℝ := (p.1:ℝ)^2 + (p.2:ℝ)^2
/-- The positive forced wavevector. -/
def f : Wave := (0,4)
/-- Real, mean-zero initial field with square support. -/
def initial (K : ℕ) (u : Field) : Prop :=
  (∀ p, u (-p) = conj (u p)) ∧ u 0 = 0 ∧
  ∀ p : Wave, p ∉ {v : Wave | v.1.natAbs ≤ K ∧ v.2.natAbs ≤ K} → u p = 0
/-- Closed Sobolev ball using all finite partial sums. -/
def ball (m : ℕ) (d : ℝ) (u : Field) : Prop :=
  let g := fun k => ‖u k‖ * (Real.sqrt (1 + freq k))^m
  0 ≤ d ∧ (∀ k, 0 ≤ g k) ∧ ∀ s : Finset Wave, ∑ k ∈ s, g k ^ 2 ≤ d^2
/-- Ordered vorticity interaction. Lean divides by zero as zero at the origin. -/
def kernel (p q : Wave) : ℝ :=
  ((p.2:ℝ)*q.1 - (p.1:ℝ)*q.2) / freq p
/-- Full nonlinear Fourier convolution. -/
def adv (u : Field) (k : Wave) : ℂ :=
  ∑' p : Wave, (kernel p (k-p) : ℂ) * (u p * u (k-p))
/-- Dynamics with viscosity ν and forcing of amplitude minus two at both signs. -/
def rhs (ν : ℝ) (u : Field) (k : Wave) : ℂ :=
  adv u k - ((ν*freq k : ℝ):ℂ)*u k -
    (if k = f then (((4:ℤ):ℂ)/2) else 0) - (if k = -f then (((4:ℤ):ℂ)/2) else 0)
/-- Bounded Sobolev trajectory satisfying the coefficient equations on [0,T]. -/
def runs (m : ℕ) (ν T : ℝ) (u : ℝ → Field) : Prop :=
  (∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ s : Finset Wave,
    ∑ k ∈ s, ‖u t k‖^2 * (1 + freq k)^m ≤ M) ∧
  ∀ t ∈ Icc 0 T, ∀ p, HasDerivWithinAt (fun s => u s p) (rhs ν (u t) p) (Icc 0 T) t
/-- Free observations and precisely the listed real triple-product readings. -/
def sameReadings (J : ListJ) (u x : Field) : Prop :=
  (∀ k, ‖u k‖ = ‖x k‖) ∧ (u f).re = (x f).re ∧
  (adv u f).re = (adv x f).re ∧ ∀ a ∈ (J : Set (Wave × Wave)),
  (u a.1*u a.2*u (-(a.1+a.2))).re = (x a.1*x a.2*x (-(a.1+a.2))).re
/-- Half the weighted sum of squared Fourier magnitudes. -/
def moment (w : Wave → ℝ) (u : Field) : ℝ :=
  (∑' p, w p * (conj (u p) * u p).re) / 2
/-- A book of k paths attains coordinate error h³ for energy and enstrophy.
The encoder chooses one index before time is universally quantified. -/
def admits (K m : ℕ) (ν : ℝ) (J : ListJ) (x : Field) (d h : ℝ) (k : ℕ) : Prop :=
  ∃ book : Fin k → ℝ → ℝ × ℝ, ∀ u : ℝ → Field, initial K (u 0) →
    ball m d (u 0 - x) → sameReadings J (u 0) x → runs m ν (2*h) u →
    ∃ i, ∀ t ∈ Icc h (2*h),
      |moment (fun p => (freq p)⁻¹) (u t) - (book i t).1| ≤ h^3 ∧
      |moment (fun _ => 1) (u t) - (book i t).2| ≤ h^3
/-- One message is optimal throughout a small positive rectangle. -/
def one (K m : ℕ) (ν : ℝ) (J : ListJ) (x : Field) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ d h : ℝ, 0 < d → d ≤ ρ → 0 < h → h ≤ ρ →
    IsLeast {k | admits K m ν J x d h k} 1
/-- The least cardinality is uniformly comparable to 1 + d^r/h. -/
def rate (K m : ℕ) (ν : ℝ) (J : ListJ) (x : Field) (r : ℝ) : Prop :=
  ∃ l L ρ : ℝ, 0 < l ∧ 0 < L ∧ 0 < ρ ∧
  ∀ d h : ℝ, 0 < d → d ≤ ρ → 0 < h → h ≤ ρ →
    ∃ k : ℕ, IsLeast {k | admits K m ν J x d h k} k ∧
      l*(1+d^r/h) ≤ k ∧ (k:ℝ) ≤ L*(1+d^r/h)
/-- Positive integers from one to five. -/
def five (r : ℝ) : Prop := r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5
/-- All rational numbers at least one. -/
def rationalOrder (r : ℝ) : Prop :=
  ∃ p q : ℕ, 0<q ∧ q≤p ∧ r=(p:ℝ)/q

variable {K m : ℕ} {ν : ℝ} {x : Field}
theorem ballEq (d : ℝ) (u : Field) : ball m d u ↔ XL.NS.PDEFlow.Sob m d u := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,c⟩

theorem admitsEq (J : ListJ) (d h : ℝ) (k : ℕ) :
    admits K m ν J x d h k ↔ XR.admitsAt K m ν J x d h k := by
  simp only [admits, ballEq, XR.admitsAt, runs, XL.Link.Runs, XL.NS.D, rhs, XL.NS.rhs, XL.NS.project, Set.mem_univ, ite_true]
  exact Iff.rfl

theorem rateEq (J : ListJ) (r : ℝ) :
    rate K m ν J x r ↔ XR.ForecastRate K m ν J x r := by
  simp only [rate, admitsEq]
  exact Iff.rfl

theorem oneEq (J : ListJ) :
    one K m ν J x ↔ XR.ExactOne K m ν J x := by
  simp only [one, admitsEq]
  exact Iff.rfl

/-- Every center has exactly one alternative for every finite observation list.
Uniqueness is among all real exponents. -/
theorem localLaw (hv : 0<ν) (hm : 12≤m) (hx : initial K x) (J : ListJ) :
    (one K m ν J x ∧ ∀ r, ¬rate K m ν J x r) ∨
    (¬one K m ν J x ∧ ∃ r, rationalOrder r ∧ rate K m ν J x r ∧
      ∀ s, rate K m ν J x s → r=s) := by
  simp only [oneEq,rateEq]
  have ix : XL.Link.Initial K x := hx
  rcases XR.higherRates hv hm ix J with h|⟨p,q,a,b,e⟩
  · exact Or.inl ⟨h,fun _ hr => XR.disjointRate hr h⟩
  · exact Or.inr ⟨XR.disjointRate e,_,⟨p,q,a,b,rfl⟩,e,fun _ h => XR.uniqueRate e h⟩
/-- The free report permits only five orders, in every initial band. -/
theorem freeBound (hv : 0<ν) (hm : 12≤m) (hx : initial K x) (r : ℝ)
    (hr : rate K m ν ∅ x r) : five r := by
  have ix : XL.Link.Initial K x := hx
  exact Exact.necessity hv hm ix ((rateEq ∅ r).mp hr)
/-- All five and only these five occur for each fixed K at least four. -/
theorem fixedBand (hv : 0<ν) (hm : 12≤m) (hK : 4≤K) (r : ℝ) :
    (∃ y, initial K y ∧ rate K m ν ∅ y r) ↔ five r := by
  simp only [rateEq]
  exact Exact.fixedBand hv hm hK r
/-- Across bands, centers and additional readings the spectrum is exactly rational. -/
theorem augmented (hv : 0<ν) (hm : 12≤m) (r : ℝ) :
    (∃ B J y, initial B y ∧ rate B m ν J y r) ↔ rationalOrder r := by
  simp only [rateEq]
  exact XU.spectrum hv hm r
/-- The constant case occurs at the zero field for every band and list. -/
theorem zeroCase (hv : 0<ν) (hm : 12≤m) (K : ℕ) (J : ListJ) :
    initial K 0 ∧ one K m ν J 0 := by
  simp only [oneEq]
  exact Exact.zeroCenter hv hm K J
end Kolmogorov
end

