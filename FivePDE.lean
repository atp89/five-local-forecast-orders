module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import FiveBase
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

-- Source module XLTrajectories
/-! # Local forecast ambiguity in two-dimensional Kolmogorov flow
See the accompanying audit for the precise scope and conventions. -/

/- SpectralJets -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
abbrev Field := Wave → ℂ
abbrev Test := Wave → ℝ
def inv (p : Wave) := (energy p)⁻¹
def unitW : Test := fun _ => 1
def squareW : Test := fun p => energy p ^ 2
def Bound (C : ℝ) (w : Field) := ∀ p, ‖w p‖ * L p ^ 3 ≤ C
def Good (u : Test) := ∀ p, |u p| ≤ L p
def Lite (u : Test) := ∀ p, |u p| ≤ L p ^ 2
theorem Good.lite {u : Test} (h : Good u) : Lite u := fun p =>
  (h p).trans (by nlinarith [L1 p])
theorem energyOne {p : Wave} (h : p ≠ 0) : 1 ≤ energy p := by
  have sq (j : ℤ) (hj : j ≠ 0) : 1 ≤ (j:ℝ)^2 := by
    have hh : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
    nlinarith [sq_abs (j:ℝ)]
  unfold energy
  by_cases e : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun t => h (Prod.ext e t)
    nlinarith [sq _ h2]
  · nlinarith [sq _ e]
theorem gi : Good inv := by
  intro p
  by_cases h : p = 0
  · subst p; simp [inv,energy,L]
  have he := energyOne h
  rw [inv,abs_inv,abs_of_pos (zero_lt_one.trans_le he)]
  exact (inv_le_one_of_one_le₀ he).trans (L1 p)
theorem gu : Good unitW := by intro p; simpa [unitW] using L1 p
theorem ge : Good energy := energyBound
theorem lq : Lite squareW := by
  intro p
  rw [squareW,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (energyBound p) _
def dot (u : Test) (w v : Field) (p : Wave) := u p * (conj (w p) * v p).re
def pairing (u : Test) (w v : Field) := ∑' p, dot u w v p
def moment (u : Test) (w : Field) := pairing u w w / 2
def inject (n : ℤ) (w : Field) := -(w (force n)).re / (n:ℝ)
theorem dotEq (u : Test) (w v : Field) (p : Wave) : dot u w v p = dot u v w p := by
  simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
theorem dotSq (u : Test) (w : Field) (p : Wave) : dot u w w p = u p * ‖w p‖^2 := by
  rw [dot, mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
def major (C : ℝ) (p : Wave) := C^2 * (1/L p^2)
theorem sumMajor (C : ℝ) : Summable (major C) := majorant.mul_left _
theorem dotBound {C : ℝ} {w v : Field} {u : Test} (hu : Lite u) (hw : Bound C w)
    (hv : Bound C v) (p : Wave) : ‖dot u w v p‖ ≤ major C p := by
  have hl := Lpos p
  rw [dot, Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (hu p) (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)).trans ?_
  rw [norm_mul,Complex.norm_conj,major,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hh : 0 ≤ C := le_trans (by positivity) (hw p)
  calc
    _ = ‖w p‖*‖v p‖*L p^4 := by ring
    _ ≤ ‖w p‖*‖v p‖*L p^6 := by gcongr; exact L1 p; norm_num
    _ = (‖w p‖*L p^3)*(‖v p‖*L p^3) := by ring
    _ ≤ C^2 := by rw [sq]; exact mul_le_mul (hw p) (hv p) (by positivity) hh
theorem sumDot {C : ℝ} {w v : Field} {u : Test} (hu : Lite u) (hw : Bound C w)
    (hv : Bound C v) : Summable (dot u w v) :=
  Summable.of_norm_bounded (sumMajor C) (dotBound hu hw hv)

/-- Termwise differentiation at either endpoint, using only the closed interval. -/
theorem sumDiff {ι : Type} {T : ℝ} {f d : ℝ → ι → ℝ} {b : ι → ℝ}
    (hb : Summable b) (hs : ∀ t ∈ Icc 0 T, Summable (f t))
    (hd : ∀ p t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => f s p) (d t p) (Icc 0 T) t)
    (hm : ∀ p t, t ∈ Icc 0 T → ‖d t p‖ ≤ b p)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∑' p, f s p) (∑' p, d t p) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun s p => slope (fun a => f a p) t s) (g := d t) hb
    (fun p => hasDerivWithinAt_iff_tendsto_slope.mp (hd p t ht))
  have ee : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, s ∈ Icc 0 T ∧ s ≠ t := self_mem_nhdsWithin
  have bound : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, ∀ p, ‖slope (fun a => f a p) t s‖ ≤ b p := by
    filter_upwards [ee] with s hst
    intro p
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hst.2))]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hd p) (hm p) (convex_Icc _ _) ht hst.1
  apply (h bound).congr'
  filter_upwards [ee] with s hst
  simp only [slope_def_field,div_eq_mul_inv]
  rw [← (hs s hst.1).tsum_sub (hs t ht), ← ((hs s hst.1).sub (hs t ht)).tsum_mul_right]

theorem realDeriv {f : ℝ → ℂ} {s : Set ℝ} {t : ℝ} {v : ℂ} (h : HasDerivWithinAt f v s t) :
    HasDerivWithinAt (fun t => (f t).re) v.re s t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ h

def D (T : ℝ) (w v : ℝ → Field) :=
  ∀ t ∈ Icc 0 T, ∀ p, HasDerivWithinAt (fun s => w s p) (v t p) (Icc 0 T) t
def Uniform (T C : ℝ) (w : ℝ → Field) := ∀ t ∈ Icc 0 T, Bound C (w t)
theorem pairDiff {T C : ℝ} {w w' v v' : ℝ → Field} {u : Test}
    (hu : Lite u) (hw : D T w w') (hv : D T v v')
    (bw : Uniform T C w) (bw' : Uniform T C w') (bv : Uniform T C v) (bv' : Uniform T C v')
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => pairing u (w s) (v s))
      (pairing u (w' t) (v t)+pairing u (w t) (v' t)) (Icc 0 T) t := by
  unfold pairing
  rw [← (sumDot hu (bw' t ht) (bv t ht)).tsum_add (sumDot hu (bw t ht) (bv' t ht))]
  refine sumDiff (f := fun s => dot u (w s) (v s))
    (d := fun s p => dot u (w' s) (v s) p + dot u (w s) (v' s) p)
    ((sumMajor C).add (sumMajor C)) (fun s hs => sumDot hu (bw s hs) (bv s hs)) ?_ ?_ ht
  · intro p a ha
    have H := (realDeriv ((hw a ha p).star.fun_mul (hv a ha p))).const_mul (u p)
    rw [Complex.add_re, mul_add] at H
    exact H
  · intro p a ha
    exact (norm_add_le _ _).trans (add_le_add (dotBound hu (bw' a ha) (bv a ha) p)
      (dotBound hu (bw a ha) (bv' a ha) p))
theorem momentDiff {T C : ℝ} {w w' : ℝ → Field} {u : Test} (hu : Lite u)
    (hw : D T w w') (bw : Uniform T C w) (bw' : Uniform T C w')
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => moment u (w s)) (pairing u (w t) (w' t)) (Icc 0 T) t := by
  have H := (pairDiff hu hw hw bw bw' bw bw' ht).div_const 2
  have e : pairing u (w' t) (w t) = pairing u (w t) (w' t) := tsum_congr (dotEq _ _ _)
  rw [e,add_self_div_two] at H
  exact H
end XL.NS
end

/- Triads -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

def tri (u : Test) (a b c : Field) (pq : Wave × Wave) :=
  let p := pq.1
  let q := pq.2
  let r := -(p+q)
  u r * kernel p q * (a p*b q*c r).re
theorem triSum {u : Test} (hu : Good u) {a b c : Field}
    (ha : decay a) (hb : decay b) (hc : decay c) : Summable (tri u a b c) := by
  let S := ∑' q, weight c q
  refine Summable.of_norm_bounded (((absSum ha).mul_of_nonneg (absSum hb) (wn a) (wn b)).mul_left (2*S)) ?_
  rintro ⟨p,q⟩
  let r := -(p+q)
  dsimp only [tri]
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  have hL := Lpos r
  have h1 := Lpos p
  have h2 := Lpos q
  refine (mul_le_mul (mul_le_mul (hu r) (kernelBound p q) (abs_nonneg _) hL.le)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ = 2*weight c r*(weight a p*weight b q) := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wb hc r) (by norm_num))
      (mul_nonneg (wn a p) (wn b q))

def turn : Wave × Wave ≃ Wave × Wave where
  toFun pq := (-(pq.1+pq.2),pq.2)
  invFun pq := (-(pq.1+pq.2),pq.2)
  left_inv := by rintro ⟨p,q⟩; dsimp; congr 1; abel
  right_inv := by rintro ⟨p,q⟩; dsimp; congr 1; abel
def flipQ : Wave × Wave ≃ Wave × Wave where
  toFun pq := (pq.1,-(pq.1+pq.2))
  invFun pq := (pq.1,-(pq.1+pq.2))
  left_inv := by rintro ⟨p,q⟩; dsimp; congr 1; abel
  right_inv := by rintro ⟨p,q⟩; dsimp; congr 1; abel

theorem cancelSum {α : Type} (e : α ≃ α) (f : α → ℝ)
    (h : ∀ a, f (e a) = -f a) : ∑' p, f p = 0 := by
  have H := e.tsum_eq f
  simp_rw [h,tsum_neg] at H
  linarith
theorem cancelE (w : Field) : ∑' p, tri inv w w w p = 0 := by
  apply cancelSum turn
  rintro ⟨p,q⟩
  have de : det (-(p+q)) q = - det p q := by simp [det]; ring
  dsimp only [tri,turn,Equiv.coe_fn_mk]
  rw [show -(-(p+q)+q) = p by abel]
  simp only [inv,kernel,de,div_eq_mul_inv,Complex.mul_re,Complex.mul_im]; ring
theorem cancelZ (w : Field) : ∑' p, tri unitW w w w p = 0 := by
  apply cancelSum flipQ
  rintro ⟨p,q⟩
  have de : det p (-(p+q)) = - det p q := by simp [det]; ring
  dsimp only [tri,flipQ,Equiv.coe_fn_mk]
  rw [show -(p+ -(p+q)) = q by abel]
  simp only [unitW,kernel,de,div_eq_mul_inv,Complex.mul_re,Complex.mul_im]; ring
def term (w : Field) (k p : Wave) := (kernel p (k-p) : ℂ) * (w p*w (k-p))
def adv (w : Field) (k : Wave) := ∑' p, term w k p
theorem termSum {w : Field} (h : decay w) (k : Wave) : Summable (term w k) := by
  refine Summable.of_norm_bounded ((absSum h).mul_left (2*∑' q, weight w q)) ?_
  intro p
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul]
  refine (mul_le_mul_of_nonneg_right (kernelBound p _) (by positivity)).trans ?_
  calc
    _ = 2*weight w (k-p)*weight w p := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wb h _) (by norm_num)) (wn _ _)
def shift : Wave × Wave ≃ Wave × Wave where
  toFun kp := (kp.2,kp.1-kp.2)
  invFun pq := (pq.1+pq.2,pq.1)
  left_inv := by rintro ⟨p,q⟩; dsimp; congr 1; abel
  right_inv := by rintro ⟨p,q⟩; dsimp; congr 1; abel
def RealField (w : Field) := ∀ p, w (-p) = conj (w p)
def Supported (A : Set Wave) (w : Field) := ∀ p, p ∉ A → w p = 0
open Classical in
def project (A : Set Wave) (w : Field) : Field := fun p => if p ∈ A then w p else 0
theorem regroup {w : Field} {A : Set Wave} {u : Test} (hu : Good u)
    (he : ∀ p, u (-p) = u p) (hw : decay w) (hr : RealField w) (hs : Supported A w) :
    HasSum (dot u w (project A (adv w))) (∑' p, tri u w w w p) := by
  have hh : Summable (fun c => tri u w w w (shift c)) := shift.summable_iff.mpr (triSum hu hw hw hw)
  rw [← shift.tsum_eq (tri u w w w),hh.tsum_prod]
  convert hh.prod.hasSum using 1
  funext k
  have e : dot u w (project A (adv w)) k = dot u w (adv w) k := by
    by_cases h : k ∈ A
    · simp [dot,project,h]
    · simp [dot,hs _ h]
  rw [e,dot,adv,← (termSum hw k).tsum_mul_left,Complex.re_tsum ((termSum hw k).mul_left _),
    ← (Complex.hasSum_re ((termSum hw k).mul_left (conj (w k))).hasSum).summable.tsum_mul_left]
  apply tsum_congr
  intro p
  dsimp only [Function.comp,shift,Equiv.coe_fn_mk,tri,term]
  rw [show p + (k-p) = k by abel,he,hr]
  rw [show conj (w k) * ((kernel p (k-p) : ℂ) * (w p * w (k-p))) =
    (kernel p (k-p) : ℂ) * (w p * w (k-p) * conj (w k)) by ring]; simp [mul_assoc]
theorem injectionH {w : Field} (hw : decay w) (n : ℤ) :
    -(adv w (force n)).re / (n:ℝ) = rawH n w := by
  have h : Summable (fun p => -(term w (force n) p).re) := (Complex.hasSum_re (termSum hw (force n)).hasSum).summable.neg
  rw [adv,Complex.re_tsum (termSum hw _),← tsum_neg,div_eq_mul_inv,← h.tsum_mul_right]
  apply tsum_congr
  intro p
  simp [term]; ring
end XL.NS
end

/- Balance -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

def rhs (A : Set Wave) (n : ℤ) (ν : ℝ) (w : Field) : Field := fun k =>
  project A (adv w) k - ((ν*energy k : ℝ):ℂ)*w k -
    (if k = force n then ((n:ℂ)/2) else 0) - (if k = -force n then ((n:ℂ)/2) else 0)
variable {A : Set Wave} {n : ℤ} {ν C : ℝ} {w : Field}
theorem Bound.dec (hw : Bound C w) : decay w :=
  ⟨C,le_trans (by have := Lpos 0; positivity) (hw 0),hw⟩
theorem eneg (p : Wave) : energy (-p) = energy p := by simp [energy]
theorem ef (n : ℤ) : energy (force n) = (n:ℝ)^2 := by simp [energy,force]
theorem fp (hn : 3 ≤ n) : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
theorem balance {u v : Test} (hu : Good u) (hv : Lite v) (he : ∀ p, u (-p) = u p)
    (link : ∀ p : Wave, p ≠ 0 → u p * energy p = v p)
    (hw : Bound C w) (hr : RealField w) (hs : Supported A w) (hz : w 0 = 0)
    (hn : 3 ≤ n) (ν : ℝ) :
    pairing u w (rhs A n ν w) = (∑' p, tri u w w w p) - 2*ν*moment v w +
      u (force n)*(n:ℝ)^2 * inject n w := by
  let d := fun k => u k * ((n:ℝ)/2) * (w k).re
  have one (a : Wave) : HasSum (fun k : Wave => if k = a then d k else 0) (d a) := by
    have hh := hasSum_single (f := fun k : Wave => if k = a then d k else 0) a (by intro k h; simp [h]) (SummationFilter.unconditional Wave)
    simpa using hh
  have H := (((regroup hu he hw.dec hr hs).sub ((sumDot hv hw hw).hasSum.mul_left ν)).sub
    (one (force n))).sub (one (-force n))
  have ee : ∀ k, dot u w (rhs A n ν w) k = dot u w (project A (adv w)) k -
      ν*dot v w w k - (if k = force n then d k else 0) - (if k = -force n then d k else 0) := by
    intro k
    by_cases h : k = 0
    · subst k; simp [dot,hz,d]
    rw [dot,dot,dot,←link k h]
    simp only [rhs,d]
    split_ifs <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  unfold pairing
  rw [tsum_congr ee,H.tsum_eq]
  have hp := fp hn
  simp only [d,he,hr (force n),Complex.conj_re,inject,moment,pairing]
  field_simp
  ring
theorem balE (hw : Bound C w) (hr : RealField w) (hs : Supported A w) (hz : w 0 = 0)
    (hn : 3 ≤ n) (ν : ℝ) :
    pairing inv w (rhs A n ν w) = inject n w - 2*ν*moment unitW w := by
  have hp := fp hn
  rw [balance gi gu.lite (by simp [inv,eneg]) (by
    intro p h; exact inv_mul_cancel₀ (by linarith [energyOne h])) hw hr hs hz hn, cancelE, inv,ef,
    inv_mul_cancel₀ (by positivity)]
  ring
theorem balZ (hw : Bound C w) (hr : RealField w) (hs : Supported A w) (hz : w 0 = 0)
    (hn : 3 ≤ n) (ν : ℝ) :
    pairing unitW w (rhs A n ν w) = (n:ℝ)^2*inject n w - 2*ν*moment energy w := by
  rw [balance gu ge.lite (by simp [unitW]) (by simp [unitW]) hw hr hs hz hn,cancelZ,unitW]; ring
theorem balP (hw : Bound C w) (hr : RealField w) (hs : Supported A w) (hz : w 0 = 0)
    (hn : 3 ≤ n) (ν : ℝ) :
    pairing energy w (rhs A n ν w) = (n:ℝ)^4*inject n w + rawT w - 2*ν*moment squareW w := by
  rw [balance ge lq eneg (by simp [squareW,sq]) hw hr hs hz hn,ef]
  change rawT w - _ + _ = _
  ring
theorem balI (hw : Bound C w) (hn : 3 ≤ n) (hf : force n ∈ A) (ν : ℝ) :
    inject n (rhs A n ν w) = 1/2 - ν*(n:ℝ)^2*inject n w + rawH n w := by
  have hp := fp hn
  have h : force n ≠ -force n := by simp [force]; omega
  rw [←injectionH hw.dec]
  simp [inject,rhs,project,hf,h,ef,pow_two]
  field_simp; ring
end XL.NS
end

/- Jet -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

structure Jet where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ
def Step (T : ℝ) (f g : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t
def Jet.Valid (j : Jet) (T : ℝ) := Step T j.a j.b ∧ Step T j.b j.c ∧ Step T j.c j.d

structure Modes where
  w : ℝ → Field
  v : ℝ → Field
  b : ℝ → Field
  c : ℝ → Field
def Modes.obs (s : Modes) (u : Test) : Jet where
  a t := moment u (s.w t)
  b t := pairing u (s.w t) (s.v t)
  c t := pairing u (s.v t) (s.v t) + pairing u (s.w t) (s.b t)
  d t := (pairing u (s.b t) (s.v t) + pairing u (s.v t) (s.b t)) +
    (pairing u (s.v t) (s.b t) + pairing u (s.w t) (s.c t))

structure Sol (s : Modes) (A : Set Wave) (n : ℤ) (ν T C : ℝ) : Prop where
  eqn : ∀ t ∈ Icc 0 T, s.v t = rhs A n ν (s.w t)
  real : ∀ t ∈ Icc 0 T, RealField (s.w t)
  mean : ∀ t ∈ Icc 0 T, s.w t 0 = 0
  supp : ∀ t ∈ Icc 0 T, Supported A (s.w t)
  d0 : D T s.w s.v
  d1 : D T s.v s.b
  d2 : D T s.b s.c
  u0 : Uniform T C s.w
  u1 : Uniform T C s.v
  u2 : Uniform T C s.b
  u3 : Uniform T C s.c
variable {A : Set Wave} {n : ℤ} {ν T C : ℝ} {s : Modes}
theorem Sol.valid (h : Sol s A n ν T C) {u : Test} (hu : Lite u) :
    (s.obs u).Valid T :=
  ⟨fun _ ht => momentDiff hu h.d0 h.u0 h.u1 ht,
   fun _ ht => pairDiff hu h.d0 h.d1 h.u0 h.u1 h.u1 h.u2 ht,
   fun _ ht => (pairDiff hu h.d1 h.d1 h.u1 h.u2 h.u1 h.u2 ht).fun_add
     (pairDiff hu h.d0 h.d2 h.u0 h.u1 h.u2 h.u3 ht)⟩
theorem Sol.E (h : Sol s A n ν T C) (hn : 3 ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (s.obs inv).b t = inject n (s.w t) - 2*ν*(s.obs unitW).a t := by
  simp only [Modes.obs,h.eqn t ht]
  exact balE (h.u0 t ht) (h.real t ht) (h.supp t ht) (h.mean t ht) hn _
theorem Sol.Z (h : Sol s A n ν T C) (hn : 3 ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (s.obs unitW).b t = (n:ℝ)^2*inject n (s.w t) - 2*ν*(s.obs energy).a t := by
  simp only [Modes.obs,h.eqn t ht]
  exact balZ (h.u0 t ht) (h.real t ht) (h.supp t ht) (h.mean t ht) hn _
theorem Sol.I (h : Sol s A n ν T C) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun a => inject n (s.w a)) (inject n (s.v t)) (Icc 0 T) t :=
  (realDeriv (h.d0 t ht (force n))).neg.div_const _
theorem Sol.E2 (h : Sol s A n ν T C) (hn : 3 ≤ n) (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (s.obs inv).c t = inject n (s.v t) - 2*ν*(s.obs unitW).b t :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hT t ht) ((h.valid gi.lite).2.1 t ht)
    (((h.I t ht).fun_sub (((h.valid gu.lite).1 t ht).const_mul (2*ν))).congr (h.E hn) (h.E hn t ht))
theorem Sol.Z2 (h : Sol s A n ν T C) (hn : 3 ≤ n) (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (s.obs unitW).c t = (n:ℝ)^2*inject n (s.v t) - 2*ν*(s.obs energy).b t :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hT t ht) ((h.valid gu.lite).2.1 t ht)
    ((((h.I t ht).const_mul ((n:ℝ)^2)).fun_sub
      (((h.valid ge.lite).1 t ht).const_mul (2*ν))).congr (h.Z hn) (h.Z hn t ht))

theorem Step.estimate {f g : ℝ → ℝ} (h : Step T f g) (hz : f 0 = 0)
    {t M : ℝ} (ht : t ∈ Icc 0 T) (hm : 0 ≤ M) (hg : ∀ a ∈ Icc 0 t, |g a| ≤ M) :
    ∀ a ∈ Icc 0 t, |f a| ≤ M*t := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  intro a ha
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun b hb => (h b (sub hb)).mono sub) (by simpa only [Real.norm_eq_abs] using hg)
    (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) ha
  simpa only [hz,sub_zero,Real.norm_eq_abs,abs_of_nonneg ha.1] using
    H.trans (mul_le_mul_of_nonneg_left (show ‖a-0‖ ≤ t by simpa [abs_of_nonneg ha.1] using ha.2) hm)
theorem compare {x y : Jet} (hx : x.Valid T) (hy : y.Valid T)
    (ha : y.a 0 = x.a 0) (hb : y.b 0 = x.b 0)
    {u v : ℝ} (hc : y.c 0 - x.c 0 = v-u)
    {t h : ℝ} (ht : t ∈ Icc 0 T) (hm : t ≤ 2*h)
    (hd : ∀ a ∈ Icc 0 t, |y.d a - x.d a| ≤ 1/16) :
    |y.a t - (x.a t - t^2/2*u + t^2/2*v)| ≤ h^3/2 := by
  let f := fun a => y.a a - x.a a - a^2/2*(v-u)
  let g := fun a => y.b a - x.b a - a*(v-u)
  let l := fun a => y.c a - x.c a - (v-u)
  have df : Step T f g := by
    intro a h
    have H := (((hasDerivAt_id' a).pow 2).div_const 2).mul_const (v-u)
    norm_num at H
    exact (hy.1 a h |>.fun_sub (hx.1 a h)).fun_sub H.hasDerivWithinAt
  have dg : Step T g l := fun a h =>
    ((hy.2.1 a h).fun_sub (hx.2.1 a h)).fun_sub (hasDerivAt_mul_const (v-u)).hasDerivWithinAt
  have dl : Step T l (fun a => y.d a - x.d a) := fun a h =>
    ((hy.2.2 a h).fun_sub (hx.2.2 a h)).sub_const _
  have ht0 := ht.1
  have hl := dl.estimate (by simp [l,hc]) ht (by norm_num) hd
  have hg := dg.estimate (by simp [g,hb]) ht (by positivity) hl
  have hf := df.estimate (by simp [f,ha]) ht (by positivity) hg t (right_mem_Icc.mpr ht0)
  rw [show y.a t - (x.a t - t^2/2*u + t^2/2*v) = f t by unfold f; ring]
  exact hf.trans (by linarith [pow_le_pow_left₀ ht0 hm 3])
end XL.NS
end

/- Family -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 460000

open MeasureTheory
variable {B : Type} [MetricSpace B] {A : Set Wave} {n : ℤ} {ν T C R : ℝ} {x : B}
def region (x : B) (R T : ℝ) := Metric.closedBall x R ×ˢ Icc (0:ℝ) T
def Joint (x : B) (R T : ℝ) (w : B → ℝ → Field) :=
  ∀ p, ContinuousOn (fun a : B × ℝ => w a.1 a.2 p) (region x R T)
structure Family (s : B → Modes) (A : Set Wave) (n : ℤ) (ν T C R : ℝ) (x : B) : Prop where
  time : 0 < T
  radius : 0 < R
  sol : ∀ y, dist y x ≤ R → Sol (s y) A n ν T C
  jw : Joint x R T (fun y => (s y).w)
  jv : Joint x R T (fun y => (s y).v)
  jb : Joint x R T (fun y => (s y).b)
  jc : Joint x R T (fun y => (s y).c)
variable {s : B → Modes}
theorem jointPair {u : Test} (hu : Lite u) {w v : B → ℝ → Field}
    (hw : Joint x R T w) (hv : Joint x R T v)
    (bw : ∀ y, dist y x ≤ R → Uniform T C (w y)) (bv : ∀ y, dist y x ≤ R → Uniform T C (v y)) :
    ContinuousOn (fun a : B × ℝ => pairing u (w a.1 a.2) (v a.1 a.2)) (region x R T) := by
  unfold pairing
  refine continuousOn_tsum (s := region x R T)
    (f := fun p (a : B × ℝ) => dot u (w a.1 a.2) (v a.1 a.2) p) ?_ (sumMajor C) ?_
  · intro p
    have H := Complex.continuous_re.comp_continuousOn
      ((continuous_star.comp_continuousOn (hw p)).mul (hv p))
    exact (continuousOn_const (c := u p)).mul H
  · intro p a ha
    exact dotBound hu (bw a.1 ha.1 a.2 ha.2) (bv a.1 ha.1 a.2 ha.2) p
theorem Family.third (F : Family s A n ν T C R x) {u : Test} (hu : Lite u) :
    ContinuousOn (fun a : B × ℝ => ((s a.1).obs u).d a.2) (region x R T) := by
  simp only [Modes.obs]
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) (ContinuousOn.add ?_ ?_)
  · exact jointPair (w := fun y => (s y).b) (v := fun y => (s y).v) (C := C) hu F.jb F.jv (fun y h => (F.sol y h).u2) (fun y h => (F.sol y h).u1)
  · exact jointPair (w := fun y => (s y).v) (v := fun y => (s y).b) (C := C) hu F.jv F.jb (fun y h => (F.sol y h).u1) (fun y h => (F.sol y h).u2)
  · exact jointPair (w := fun y => (s y).v) (v := fun y => (s y).b) (C := C) hu F.jv F.jb (fun y h => (F.sol y h).u1) (fun y h => (F.sol y h).u2)
  · exact jointPair (w := fun y => (s y).w) (v := fun y => (s y).c) (C := C) hu F.jw F.jc (fun y h => (F.sol y h).u0) (fun y h => (F.sol y h).u3)
theorem Family.small (F : Family s A n ν T C R x) {u : Test} (hu : Lite u) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x ≤ r → ∀ t ∈ Icc 0 r,
      |((s y).obs u).d t - ((s x).obs u).d t| ≤ 1/16 := by
  have h0 : (x,(0:ℝ)) ∈ region x R T := ⟨Metric.mem_closedBall_self F.radius.le,le_rfl,F.time.le⟩
  obtain ⟨d,hd,H⟩ := (Metric.continuousWithinAt_iff (f := fun a : B × ℝ => ((s a.1).obs u).d a.2) (s := region x R T) (a := (x,0))).mp (F.third hu _ h0) (1/32) (by norm_num)
  let r := min R (min T (d/2))
  have hr : 0 < r := lt_min F.radius (lt_min F.time (by positivity))
  refine ⟨r,hr,?_⟩
  intro y hy t ht
  have aux (z : B) (hz : dist z x ≤ r) :
      |((s z).obs u).d t - ((s x).obs u).d 0| < 1/32 := by
    have e : (z,t) ∈ region x R T :=
      ⟨hz.trans (min_le_left _ _),ht.1,ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hrd : r < d := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    have hzt : dist (z,t) (x,(0:ℝ)) < d := by
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact max_lt (hz.trans_lt hrd) (ht.2.trans_lt hrd)
    rw [← Real.dist_eq]
    have hh := H (x := (z,t)) e hzt
    exact hh
  have a := abs_lt.mp (aux y hy)
  have b := abs_lt.mp (aux x (by simpa using hr.le))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def forecast (s : B → Modes) (y : B) (t : ℝ) : Code.Pair :=
  (((s y).obs inv).a t,((s y).obs unitW).a t)
def hidden (n : ℤ) (s : Modes) : Code.Pair :=
  (inject n (s.v 0),(s.obs energy).b 0)
def report (n : ℤ) (s : Modes) :=
  (inject n (s.w 0),(s.obs inv).a 0,(s.obs unitW).a 0,(s.obs energy).a 0)
def fiber (r : B → Fin 3 → ℝ) (x : B) (δ : ℝ) := {y | r y = r x ∧ dist y x ≤ δ}
def basePath (n : ℤ) (ν : ℝ) (s : B → Modes) (x : B) (t : ℝ) : Code.Pair :=
  let u := hidden n (s x)
  ((forecast s x t).1 - t^2/2*u.1, (forecast s x t).2 - t^2/2*((n:ℝ)^2*u.1-2*ν*u.2))

theorem expansion (F : Family s A n ν T C R x) (hn : 3 ≤ n)
    {r : B → Fin 3 → ℝ} {U : B → Code.Pair}
    (init : ∀ y, dist y x ≤ R → hidden n (s y) = U y)
    (fixed : ∀ y, dist y x ≤ R → r y = r x → report n (s y) = report n (s x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ h : ℝ, δ ≤ ρ → 0 < h → h ≤ ρ →
      Code.Expansion (fiber r x δ) (forecast s) U ((n:ℝ)^2) (2*ν) h (basePath n ν s x) := by
  obtain ⟨a,ha,e⟩ := F.small gi.lite
  obtain ⟨b,hb,z⟩ := F.small gu.lite
  let d := min R (min T (min a b))
  have hp := lt_min F.radius (lt_min F.time (lt_min ha hb))
  refine ⟨d/2,by change 0 < d at hp; positivity,?_⟩
  rintro δ h hδ hh hs y ⟨hy,hd⟩ t ht
  have ht0 := hh.le.trans ht.1
  have htd : t ≤ d := by linarith [ht.2]
  have hyd : dist y x ≤ d := by linarith
  obtain ⟨hR,hT,ha',hb'⟩ := (show d ≤ R ∧ d ≤ T ∧ d ≤ a ∧ d ≤ b by
    simp only [d,← le_min_iff]; exact le_rfl)
  have hx := F.sol x (by simpa using F.radius.le)
  have hY := F.sol y (hyd.trans hR)
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,F.time.le⟩
  have hr := fixed y (hyd.trans hR) hy
  simp only [report,Prod.mk.injEq] at hr
  have hE : ((s y).obs inv).b 0 = ((s x).obs inv).b 0 := by
    rw [hY.E hn _ hz,hx.E hn _ hz,hr.1,hr.2.2.1]
  have hZ : ((s y).obs unitW).b 0 = ((s x).obs unitW).b 0 := by
    rw [hY.Z hn _ hz,hx.Z hn _ hz,hr.1,hr.2.2.2]
  rw [←init y (hyd.trans hR)]
  have he : t ∈ Icc 0 T := ⟨ht0,htd.trans hT⟩
  constructor
  · exact compare (hx.valid gi.lite) (hY.valid gi.lite) hr.2.1 hE
      (u := (hidden n (s x)).1) (v := (hidden n (s y)).1)
      (by rw [hx.E2 hn F.time _ hz,hY.E2 hn F.time _ hz,hZ]; simp [hidden])
      he ht.2 (fun l hl => e y (hyd.trans ha') l ⟨hl.1,hl.2.trans (htd.trans ha')⟩)
  · exact compare (hx.valid gu.lite) (hY.valid gu.lite) hr.2.2.1 hZ
      (u := (n:ℝ)^2*(hidden n (s x)).1-2*ν*(hidden n (s x)).2)
      (v := (n:ℝ)^2*(hidden n (s y)).1-2*ν*(hidden n (s y)).2)
      (by rw [hx.Z2 hn F.time _ hz,hY.Z2 hn F.time _ hz]; rfl)
      he ht.2 (fun l hl => z y (hyd.trans hb') l ⟨hl.1,hl.2.trans (htd.trans hb')⟩)
end XL.NS
end

/- Vertical -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

def pole (n : ℤ) (i : J) : Wave := (0,height n i)
def ampV (n : ℤ) (z : Z sizes) (i : J) : ℂ := (√(shell n i) • pair 2 0) (z i)
def doublet (a : Wave) (u : ℂ) : Field := fun p =>
  (if p = a then u else 0) + (if p = -a then conj u else 0)
def vertical (n : ℤ) (z : Z sizes) : Field := fun p =>
  ∑ i, doublet (pole n i) (ampV n z i) p
def smooth (n : ℤ) (m : ℕ) (I : ℝ) (x : PDE.Space n) : Field := fun p =>
  ansatz n m I x.1 x.2.1 x.2.2.2 p + vertical n x.2.2.1 p
theorem verticalOff (n : ℤ) (z : Z sizes) (p : Wave) (hp : p.1 ≠ 0) :
    vertical n z p = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [doublet,pole,Prod.ext_iff,hp]
theorem verticalDecay (n : ℤ) (z : Z sizes) : decay (vertical n z) := by
  apply decayFinite ((Finset.univ.image (pole n)) ∪ (Finset.univ.image (fun i => -pole n i)))
  intro p h
  apply Finset.sum_eq_zero
  intro i _
  have h1 : p ≠ pole n i := fun e => h (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,e.symm⟩))
  have h2 : p ≠ -pole n i := fun e => h (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,e.symm⟩))
  simp [doublet,h1,h2]
def cycle : Wave × Wave ≃ Wave × Wave := flipQ.trans (Equiv.prodComm _ _)
def linTri (a v : Field) (b : Wave × Wave) :=
  tri energy v a a b + tri energy a v a ((Equiv.prodComm _ _) b) +
    tri energy a a v (cycle.symm b)
theorem linTriSum {a v : Field} (ha : decay a) (hv : decay v) :
    HasSum (linTri a v) ((∑' t,tri energy v a a t) + (∑' t,tri energy a v a t) +
      (∑' t,tri energy a a v t)) :=
  ((triSum ge hv ha ha).hasSum.add ((Equiv.prodComm _ _).hasSum_iff.mpr
    (triSum ge ha hv ha).hasSum)).add (cycle.symm.hasSum_iff.mpr (triSum ge ha ha hv).hasSum)
theorem rawSplit {a : Field} (ha : decay a) (n : ℤ) (z : Z sizes) :
    rawT (fun p => a p + vertical n z p) = rawT a + (∑' t, linTri a (vertical n z) t) := by
  let v := vertical n z
  have hv := verticalDecay n z
  rw [(linTriSum ha hv).tsum_eq]
  have H := (triSum ge ha ha ha).hasSum.add (((triSum ge hv ha ha).hasSum.add
    (triSum ge ha hv ha).hasSum).add (triSum ge ha ha hv).hasSum)
  change _ = (∑' t,tri energy a a a t) + _
  rw [← H.tsum_eq]
  apply tsum_congr
  rintro ⟨p,q⟩
  let r := -(p+q)
  by_cases d : det p q = 0
  · simp [tri,kernel,d]
  have b1 : v p = 0 ∨ v q = 0 := by
    by_cases h : p.1 = 0
    · right; apply verticalOff; intro hq; exact d (by simp [det,h,hq])
    exact Or.inl (verticalOff n z p h)
  have b2 : v p = 0 ∨ v r = 0 := by
    by_cases h : p.1 = 0
    · right; apply verticalOff; intro hr; simp [r,h] at hr; exact d (by simp [det,h,hr])
    exact Or.inl (verticalOff n z p h)
  have b3 : v q = 0 ∨ v r = 0 := by
    by_cases h : q.1 = 0
    · right; apply verticalOff; intro hr; simp [r,h] at hr; exact d (by simp [det,h,hr])
    exact Or.inl (verticalOff n z q h)
  have H0 : (v p = 0 ∧ v q = 0) ∨ (v p = 0 ∧ v r = 0) ∨ (v q = 0 ∧ v r = 0) := by tauto
  change energy r * kernel p q * ((a p+v p)*(a q+v q)*(a r+v r)).re =
    tri energy a a a (p,q) + (tri energy v a a (p,q) + tri energy a v a (p,q) + tri energy a a v (p,q))
  rcases H0 with h|h|h <;>
    simp only [tri,← show r = -(p+q) from rfl,h.1,h.2,add_zero,zero_mul,mul_zero,
      Complex.zero_re,mul_add,add_mul,Complex.add_re,zero_add]
theorem placement {a : Field} (ha : decay a) (v : Field) (p : Wave) :
    ∑' q, linTri a v (p,q) = (derivative a p * v p).re := by
  rw [derivative,← (sumDerivative ha p).tsum_mul_right,
    Complex.re_tsum ((sumDerivative ha p).mul_right _)]
  apply tsum_congr
  intro q
  have ec : cycle.symm (p,q) = (q,-(p+q)) := by
    change (q,-(q+p)) = _; rw [add_comm]
  unfold linTri
  rw [ec]
  simp only [tri,Equiv.prodComm_apply,Prod.swap_prod_mk,show q+p = p+q by abel,show -(q+ -(p+q)) = p by abel]
  rw [show a q*v p*a (-(p+q)) = v p*a q*a (-(p+q)) by ring,
      show a q*a (-(p+q))*v p = v p*a q*a (-(p+q)) by ring]
  generalize energy (-(p+q)) = x
  generalize energy p = y
  generalize kernel p q = c
  generalize kernel q p = d
  generalize kernel q (-(p+q)) = e
  rw [show ((x*(c+d)+y*e:ℝ):ℂ)*a q*a (-(p+q))*v p =
      ((x*(c+d)+y*e:ℝ):ℂ)*(v p*a q*a (-(p+q))) by ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring
theorem verticalT {a : Field} (ha : decay a) (n : ℤ) (z : Z sizes) :
    rawT (fun p => a p + vertical n z p) = rawT a + zl (vert n a) z := by
  rw [rawSplit ha,(linTriSum ha (verticalDecay n z)).summable.tsum_prod]
  congr 1
  simp_rw [placement ha]
  have H (i : J) : HasSum (fun p => (derivative a p * doublet (pole n i) (ampV n z i) p).re)
      (vert n a i (z i)) := by
    have H := (hasSum_ite_eq (pole n i) (derivative a (pole n i)*ampV n z i).re).add
      (hasSum_ite_eq (-pole n i) (derivative a (-pole n i)*conj (ampV n z i)).re)
    convert H using 1
    · funext p
      simp only [doublet,mul_add,Complex.add_re]
      split_ifs <;> simp_all only [mul_zero,Complex.zero_re]
    · rfl
  have H' := hasSum_sum (s := Finset.univ) (fun i _ => H i)
  rw [zl,← H'.tsum_eq]
  apply tsum_congr
  intro p
  simp [vertical,Finset.mul_sum]
end XL.NS
end

/- InitialMaps -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

def finite (K n : ℤ) (I : ℝ) (x : Square.Space K n) : Field :=
  field (fun p => background K n I x.2.2.2 p + Xmap p x.1 + Ymap n p x.2.1) (Zmap K) x.2.2.1
theorem finiteH {a : Field} {K : ℤ} (ha : Supported (↑(grid K)) a) (n : ℤ) :
    rawH n a = pureH K n a := by
  apply tsum_eq_sum
  intro p h; simp [ha _ h]
theorem finiteT {a : Field} {K : ℤ} (ha : Supported (↑(grid K)) a) :
    rawT a = Tsum K a := by
  unfold rawT Tsum
  rw [tsum_eq_sum (s := grid K ×ˢ grid K),Finset.sum_product]
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : -(p+q) ∈ grid K
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h,ha _ h,mul_zero,Complex.zero_re]
  · rintro ⟨p,q⟩ h
    simp only [Finset.mem_product,not_and_or] at h
    rcases h with hp|hq
    · simp [ha _ hp]
    · simp [ha _ hq]
theorem verticalH (n : ℤ) (a : Field) (z : Z sizes) :
    rawH n (fun p => a p + vertical n z p) = rawH n a := by
  apply tsum_congr
  intro p
  by_cases h : p.1 = 0
  · simp [kernel,det,h,force]
  have hq : (force n-p).1 ≠ 0 := by simp [force,h]
  simp [verticalOff n z p h,verticalOff n z _ hq]

def crossTerm (a w : Field) (n : ℤ) (p : Wave) :=
  -(kernel p (force n-p)/(n:ℝ)) * (w p*a (force n-p)).re
theorem rawCross {a w : Field} {n K : ℤ} (ha : decay a) (hw : Supported (↑(grid K)) w) :
    rawH n (fun p => a p + w p) = rawH n a + pureH K n w + interact K n a w := by
  let f := crossTerm a w n
  let g := fun p => -(kernel (force n-p) p/(n:ℝ)) * (w p*a (force n-p)).re
  have hf : ∀ p ∉ grid K, f p = 0 := by intro p h; simp [f,crossTerm,hw _ h]
  have hg : ∀ p ∉ grid K, g p = 0 := by intro p h; simp [g,hw _ h]
  have hi : interact K n a w = (∑' p, f p) + ∑' p, g (force n-p) := by
    have e : ∑' p, g (force n-p) = ∑' p, g p := (Equiv.subLeft (force n)).tsum_eq g
    rw [e,tsum_eq_sum hf,tsum_eq_sum hg,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp only [f,g,crossTerm,mul_comm (a _) (w _)]
    ring
  have gg : Summable (fun p => g (force n-p)) :=
    (Equiv.subLeft (force n)).summable_iff.mpr (summable_of_ne_finset_zero hg)
  rw [hi,← finiteH hw]
  have H := ((sumH ha n).add (sumH (decayFinite (grid K) w hw) n)).hasSum
  unfold rawH
  rw [← (sumH ha n).tsum_add (sumH (decayFinite (grid K) w hw) n),
      ← (summable_of_ne_finset_zero hf).tsum_add gg,← H.summable.tsum_add
       ((summable_of_ne_finset_zero hf).add gg)]
  apply tsum_congr
  intro p
  simp only [f,g,crossTerm,sub_sub_cancel,mul_add,add_mul,mul_comm (w (force n-p)) (a p),Complex.add_re]
  ring

variable {K n : ℤ} {m : ℕ} {ν : ℝ}
theorem smoothH (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν) (I : ℝ) (x : PDE.Space n) :
    (PDE.flow n hn m ν I hv |>.output x).1 = 1/2 - ν*(n:ℝ)^2*I + rawH n (smooth n m I x) := by
  let w := picked n n x.1 x.2.1 0
  have hw : Supported (↑(grid n)) w := fun p hp => miss _ _ _ p (fun e => hp (fits hn le_rfl e))
  have ea : ansatz n m I x.1 x.2.1 x.2.2.2 = fun p => bg n m I x.2.2.2 p + w p := by
    funext p; simp [ansatz,w,picked,add_assoc]
  unfold smooth
  rw [verticalH,ea,rawCross (tailDecay n hm I _) hw]
  unfold w
  rw [isolated hn le_rfl]
  unfold picked
  simp only [Pi.zero_apply,map_zero,Finset.sum_const_zero,add_zero]
  rw [interactAdd,interactLin,interactLin]
  simp only [PDE.flow,Model.output,horizontal,zl,LinearMap.zero_apply,Finset.sum_const_zero]
  ring
theorem smoothT (hn : 3 ≤ n) (hm : 12 ≤ m) (I : ℝ) (x : PDE.Space n) :
    rawT (smooth n m I x) = rawT (ansatz n m I x.1 x.2.1 x.2.2.2) +
      zl (vert n (ansatz n m I x.1 x.2.1 x.2.2.2)) x.2.2.1 :=
  verticalT (fullDecay hn hm I _ _ _) _ _

theorem finiteI (hn : 3 ≤ n) (hk : n ≤ K) (I : ℝ) (x : Square.Space K n) :
    inject n (finite K n I x) = I := by
  have hp := fp hn
  have hz (i : J) : Zmap K i (force n) = 0 := Zsupp _ _ _ (by simp [line,force]; omega)
  have hu : Square.upper (force n) := Or.inl (by change 0 < n; omega)
  simp only [inject,finite,field,hz,background,hu,ite_true]
  simp [upperCoeff,Xmap,Ymap,row,force]
  field_simp
theorem smoothI (hn : 3 ≤ n) (m : ℕ) (I : ℝ) (x : PDE.Space n) :
    inject n (smooth n m I x) = I := by
  have hp := fp hn
  have hz : vertical n x.2.2.1 (force n) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have a : force n ≠ pole n i := by simp [pole,force,height]; omega
    have b : force n ≠ -pole n i := by simp [pole,force,height]; omega
    simp [doublet,a,b]
  have hu : Square.upper (force n) := Or.inl (by change 0 < n; omega)
  simp only [inject,smooth,hz,ansatz,PDE.bg,hu,ite_true]
  simp [posCoeff,Xmap,Ymap,row,force]
  field_simp
end XL.NS
end

/- Mass -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

open Classical
open scoped RealInnerProductSpace
def Mass (u : Test) (w : Field) (a : ℝ) :=
  HasSum (fun p => if Square.upper p then u p * ‖w p‖^2 else 0) a
structure Weight (j : ℕ) (u : Test) : Prop where
  even : ∀ p : Wave, u (-p) = u p
  link : ∀ p : Wave, Square.upper p → u p * energy p = energy p ^ j
variable {u : Test} {j : ℕ} {w v : Field} {a b : ℝ}
theorem wi : Weight 0 inv := by
  refine ⟨by simp [inv,eneg],?_⟩
  intro p h
  have hp : p ≠ 0 := by intro e; subst p; simp [Square.upper] at h
  rw [inv,inv_mul_cancel₀ (by linarith [energyOne hp]),pow_zero]
theorem wu : Weight 1 unitW := ⟨by simp [unitW],by simp [unitW]⟩
theorem we : Weight 2 energy := ⟨eneg,by simp [sq]⟩
theorem wq : Weight 3 squareW := ⟨by simp [squareW,eneg],by intro p _; unfold squareW; ring⟩
theorem Mass.eval (h : Mass u w a) (hu : Weight j u) (hr : RealField w) (hz : w 0 = 0) :
    moment u w = a := by
  have H := h.add ((Equiv.neg Wave).hasSum_iff.mpr h)
  have he : pairing u w w = a+a := by
    rw [pairing,←H.tsum_eq]
    apply tsum_congr
    intro p
    rw [dotSq]
    change _ = (if Square.upper p then _ else _) + (if Square.upper (-p) then u (-p)*‖w (-p)‖^2 else 0)
    rw [hu.even,hr,Complex.norm_conj]
    by_cases hp : p = 0
    · subst p; simp [hz]
    obtain ⟨k,l⟩ := p
    have he : Square.upper (-(k,l)) ↔ ¬ Square.upper (k,l) := by
      simp [Square.upper,Prod.ext_iff] at hp ⊢; omega
    by_cases h : Square.upper (k,l)
    · simp only [he,h,not_true_eq_false,ite_true,ite_false,add_zero]
    simp only [he,h,not_false_eq_true,ite_true,ite_false,zero_add]
  rw [moment,he,add_self_div_two]
theorem Mass.add (h : Mass u w a) (k : Mass u v b)
    (dis : ∀ p, Square.upper p → w p = 0 ∨ v p = 0) :
    Mass u (fun p => w p+v p) (a+b) := by
  unfold Mass at *
  convert h.add k using 1
  funext p
  by_cases hp : Square.upper p
  · rcases dis p hp with e|e <;> simp [e]
  simp [hp]
theorem Mass.sum {ι : Type} [Fintype ι] {f : ι → Field} {A : ι → ℝ}
    (h : ∀ i, Mass u (f i) (A i))
    (dis : ∀ p, Square.upper p → ∀ i k, f i p ≠ 0 → f k p ≠ 0 → i = k) :
    Mass u (fun p => ∑ i, f i p) (∑ i, A i) := by
  unfold Mass at *
  convert hasSum_sum (s := Finset.univ) (fun i _ => h i) using 1
  funext p
  by_cases hp : Square.upper p
  · simp only [ite_eq_left hp]
    by_cases e : ∃ i, f i p ≠ 0
    · obtain ⟨i,hi⟩ := e
      have hh (k : ι) (_ : k ∈ Finset.univ) (hk : k ≠ i) : f k p = 0 :=
        Classical.byContradiction (fun he => hk (dis p hp k i he hi))
      rw [Finset.sum_eq_single i hh (by simp),Finset.sum_eq_single i
        (fun k h1 h2 => by simp [hh k h1 h2]) (by simp)]
    push Not at e; simp [e]
  simp [hp]
theorem massOne (p : Wave) (hp : Square.upper p) (c : ℂ)
    (e : ∀ q, Square.upper q → w q = if q = p then c else 0) :
    Mass u w (u p * ‖c‖^2) := by
  unfold Mass
  convert hasSum_ite_eq p (u p*‖c‖^2) using 1
  funext q
  by_cases h : q = p
  · subst q; simp [hp,e _ hp]
  by_cases hq : Square.upper q
  · simp [e q hq,h]
  simp [h,hq]
theorem massRow {l t : ℤ} (hl : 0 < l) (ht : 0 < t) (hu : Weight j u)
    {d : ℝ} (hd : energy (l,t) = d) (c e : ℂ)
    (hw : ∀ p, Square.upper p → w p = if p = (-l,t) then √d • c else if p = (l,t) then √d • e else 0) :
    Mass u w (d^j*(‖c‖^2+‖e‖^2)) := by
  have h1 : Square.upper (-l,t) := .inl ht
  have h2 : Square.upper (l,t) := .inl ht
  have aux (p : Wave) (hp : Square.upper p) (h : energy p = d) (z : ℂ) :
      u p * ‖√d • z‖^2 = d^j*‖z‖^2 := by
    have hd0 : 0 ≤ d := by rw [← h]; unfold energy; positivity
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hd0,← mul_assoc,← h,hu.link p hp]
  rw [mul_add,← aux _ h1 (by simpa [energy] using hd) c,← aux _ h2 hd e]
  have H := (massOne (u := u) (w := fun p => if p = (-l,t) then √d • c else 0)
     _ h1 (√d • c) (by intros; rfl)).add
    (massOne (w := fun p => if p = (l,t) then √d • e else 0) _ h2 (√d • e) (by intros; rfl))
    (by intro p _; by_cases h : p = (-l,t); right; subst p; simp [show -l ≠ l by omega]; left; simp [h])
  unfold Mass at *
  convert H using 1
  funext p
  by_cases hp : Square.upper p
  · rw [hw _ hp]; by_cases h : p = (-l,t)
    · subst p; simp [show -l ≠ l by omega]
    simp [h]
  simp [hp]
theorem pair4 (x : V) : ‖pair 4 0 x‖^2 + ‖pair 4 2 x‖^2 = ‖x‖^2 := by
  rw [←real_inner_self_eq_norm_sq x,PiLp.inner_apply,Fin.sum_univ_four]
  simp [pair,coord,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring
theorem pair2 (x : E 2) : ‖pair 2 0 x‖^2 = ‖x‖^2 := by
  rw [←real_inner_self_eq_norm_sq x,PiLp.inner_apply,Fin.sum_univ_two]
  simp [pair,coord,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring
theorem massX (hu : Weight j u) (x : V) : Mass u (fun p => Xmap p x) (2^j * ‖x‖^2) := by
  rw [←pair4]
  apply massRow (l:=1) (t:=1) (by decide) (by decide) hu (by norm_num [energy])
  rintro ⟨a,b⟩ hp
  simp only [Square.upper] at hp
  simp only [Xmap,row,Prod.mk.injEq]
  split_ifs <;> first | omega | simp
theorem massY {n : ℤ} (hn : 3 ≤ n) (hu : Weight j u) (x : V) :
    Mass u (fun p => Ymap n p x) (B n ^j * ‖x‖^2) := by
  have e : ‖x‖^2 = ‖-(reflect (pair 4 2)) x‖^2 + ‖reflect (pair 4 0) x‖^2 := by
    rw [←pair4,add_comm]
    simp [reflect]
  rw [e]
  apply massRow (l:=1) (t:=n-1) (d:=B n) (by decide) (by omega) hu rfl
  rintro ⟨a,b⟩ hp
  simp only [Square.upper] at hp
  simp only [Ymap,row,Prod.mk.injEq]
  split_ifs <;> first | omega | simp
end XL.NS
end

/- BackgroundMass -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

open Classical
variable {u : Test} {j : ℕ} {n K : ℤ} {m : ℕ}
theorem restMass {S : Set Wave} {w : Field} {f : Option (S × Bool) → ℝ}
    {a b : ℝ} (hf : HasSum f a)
    (hu : Square.upper (force n)) (ho : force n ∉ S)
    (he : u (force n) * ‖w (force n)‖^2 = b + f none)
    (hs : ∀ p : S, Square.upper p.val ∧ u p.val * ‖w p.val‖^2 = f (some (p,false)) + f (some (p,true)))
    (hz : ∀ p, Square.upper p → p ≠ force n → p ∉ S → w p = 0) : Mass u w (b+a) := by
  let g := f ∘ some
  have hg : Summable g := hf.summable.comp_injective (fun _ _ h => Option.some.inj h)
  have h : a = f none + ∑' i, g i := by
    rw [←hf.tsum_eq,hf.summable.tsum_eq_add_tsum_ite none]
    congr 1
    have H := Function.Injective.tsum_eq (g := some) (fun _ _ h => Option.some.inj h)
      (f := fun i => if i = none then 0 else f i)
      (by rintro (_|i) hi; · simp [Function.mem_support] at hi
          exact ⟨i,rfl⟩)
    simpa [g,Function.comp_def] using H.symm
  have ht := hg.prod.hasSum
  let D := fun p : Wave => if Square.upper p then u p * ‖w p‖^2 else 0
  have hr : HasSum (S.indicator D) (∑' i, g i) := by
    rw [hg.tsum_prod,← hasSum_subtype_iff_indicator]
    convert ht using 1
    funext p
    simp only [Function.comp_apply,D,ite_eq_left (hs p).1,tsum_bool,(hs p).2]
    rfl
  rw [h,← add_assoc,← he]
  unfold Mass
  convert (hasSum_ite_eq (force n) (u (force n)*‖w (force n)‖^2)).add hr using 1
  funext p
  by_cases e : p = force n
  · subst p; simp [hu,ho]
  by_cases h : p ∈ S
  · simp [h,e,D]
  by_cases h' : Square.upper p
  · simp [h,e,hz p h' e h]
  simp [h,e,h']
theorem forcingMass (hn : 3 ≤ n) (hu : Weight j u) (I y : ℝ) :
    u (force n)*‖(n:ℂ)*(-(I:ℂ)+Complex.I*y)‖^2 = ((n:ℝ)^2)^j*(I^2+y^2) := by
  have h := hu.link (force n) (.inl (by change 0 < n; omega))
  rw [ef] at h
  rw [norm_mul,mul_pow,←mul_assoc]
  have e : ‖(n:ℂ)‖^2 = (n:ℝ)^2 := by simp
  rw [e,h,←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]; ring
theorem otherMass {p : Wave} (hp : Square.upper p) (hu : Weight j u) (x y d : ℝ) (hd : 0 < d) :
    u p*‖(√(energy p/d):ℂ)*((x:ℂ)+Complex.I*y)‖^2 =
      energy p^j/d*‖x‖^2 + energy p^j/d*‖y‖^2 := by
  have he : 0 ≤ energy p := by unfold energy; positivity
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),
    ←Complex.normSq_eq_norm_sq,← mul_assoc,← mul_div_assoc,hu.link p hp]
  simp [Complex.normSq_apply]; ring
theorem finiteRest (K : ℤ) (hn : 3 ≤ n) (hu : Weight j u) (I : ℝ) (r : Rest K n) :
    Mass u (background K n I r) (((n:ℝ)^2)^j * I^2 + Model.spectral (nodes K n) j r) := by
  have hf : Square.upper (force n) := .inl (by change 0 < n; omega)
  have ho : force n ∉ others K n := by simp [others,reserved]
  refine restMass (S := ↑(others K n)) (f := fun i => nodes K n i ^ j * ‖r i‖^2)
    (hasSum_fintype _) hf ho ?_ ?_ ?_
  · simp only [background,hf,upperCoeff,↓reduceIte,nodes,forcingMass hn hu,
      Real.norm_eq_abs,sq_abs]; ring
  · rintro ⟨p,hp⟩
    change p ∈ others K n at hp
    have h := (Finset.mem_filter.mp hp).2
    have he : p ≠ force n := fun e => h.2 (.inl e)
    refine ⟨h.1,?_⟩
    simp only [background,h.1,ite_true,upperCoeff,he,ite_false,hp,↓reduceDIte,nodes]
    simpa only [div_one] using otherMass h.1 hu (r (some (⟨p,hp⟩,false)))
      (r (some (⟨p,hp⟩,true))) 1 zero_lt_one
  · intro p h he hp
    change p ∉ others K n at hp
    simp [background,h,upperCoeff,he,hp]
theorem smoothRest (hn : 3 ≤ n) (hm : 12 ≤ m) (hu : Weight j u) (hj : j ≤ 3) (I : ℝ) (r : Tail n) :
    Mass u (PDE.bg n m I r) (((n:ℝ)^2)^j * I^2 + spectralSeries (weights n m) j r) := by
  have hf : Square.upper (force n) := .inl (by change 0 < n; omega)
  refine restMass (S := {p | Square.upper p ∧ ¬ special n p}) (weightedSum (valid n hm) r j hj)
    hf (by simp [special]) ?_ ?_ ?_
  · simp only [PDE.bg,hf,posCoeff,↓reduceIte,forcingMass hn hu,
      Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt ((valid n hm 0 (by decide) none).1)]
    simp only [weights,node,pow_zero]; ring
  · rintro ⟨p,hp⟩
    change Square.upper p ∧ ¬special n p at hp
    have he : p ≠ force n := fun e => hp.2 (.inl e)
    refine ⟨hp.1,?_⟩
    simp only [PDE.bg,hp.1,ite_true,posCoeff,he,ite_false,hp,weights,node]
    have h : 0 ≤ energy p := by unfold energy; positivity
    exact otherMass hp.1 hu _ _ _ (by positivity)
  · intro p h he hp
    change ¬(Square.upper p ∧ ¬special n p) at hp
    simp only [PDE.bg,ite_eq_left h,posCoeff,ite_eq_right he,dite_eq_right hp]
end XL.NS
end

/- ZM -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

variable {u : Test} {j : ℕ} {n K : ℤ}
theorem axial {t : ℤ} (ht : 0 < t) (hu : Weight j u) {d : ℝ} (hd : energy (0,t) = d)
    (x : E 2) {w : Field}
    (hw : ∀ p, Square.upper p → w p = if p = (0,t) then √d • pair 2 0 x else 0) :
    Mass u w (d^j * ‖x‖^2) := by
  have hp : Square.upper (0,t) := .inl ht
  have hd0 : 0 ≤ d := by rw [←hd]; unfold energy; positivity
  have h := massOne (u:=u) (0,t) hp _ hw
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hd0,←mul_assoc,
      ←hd,hu.link _ hp,hd,pair2] at h
  exact h
theorem finiteBlock (hK : 3 ≤ K) (hu : Weight j u) (i : J) (z : E (dims i)) :
    Mass u (fun p => Zmap K i p z) (shells K i ^j * ‖z‖^2) := by
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl
  · change Mass u _ ((1:ℝ)^j * ‖(z : E 2)‖^2)
    apply axial (t:=1) (by decide) hu (by norm_num [energy]) z
    rintro ⟨a,b⟩ h
    simp [Square.upper] at h
    norm_num [Zmap,line,shells,dims]
    split_ifs <;> first | omega | rfl
  · change Mass u _ ((4:ℝ)^j * ‖(z : E 2)‖^2)
    apply axial (t:=2) (by decide) hu (by norm_num [energy]) z
    rintro ⟨a,b⟩ h
    simp [Square.upper] at h
    norm_num [Zmap,line,shells,dims]
    split_ifs <;> first | omega | rfl
  · change Mass u _ (energy (K,K-1)^j * ‖(z : V)‖^2)
    erw [← pair4 (z : V)]
    apply massRow (l:=K) (t:=K-1) (by omega) (by omega) hu rfl
    rintro ⟨a,b⟩ h
    simp [Square.upper] at h
    norm_num [Zmap,line,shells,dims,row]
    split_ifs <;> first | omega | rfl
  · change Mass u _ (energy (K,K)^j * ‖(z : V)‖^2)
    erw [← pair4 (z : V)]
    apply massRow (l:=K) (t:=K) (by omega) (by omega) hu rfl
    rintro ⟨a,b⟩ h
    simp [Square.upper] at h
    norm_num [Zmap,line,shells,dims,row]
    split_ifs <;> first | omega | rfl
theorem finiteZ (hK : 3 ≤ K) (hu : Weight j u) (z : Z dims) :
    Mass u (fun p => ∑ i, Zmap K i p (z i)) (zm (shells K) j z) := by
  refine Mass.sum (f := fun i p => Zmap K i p (z i)) (A := fun i => shells K i ^j * ‖z i‖^2)
    (fun i => finiteBlock hK hu i _) ?_
  intro p _ i k a b
  have e : line i K p := by by_contra h; simp [Zsupp K i p h] at a
  have f : line k K p := by by_contra h; simp [Zsupp K k p h] at b
  rcases e with e|e|e|e <;> rcases f with f|f|f|f <;> first | exact e.1.trans f.1.symm | omega
theorem posPole (hn : 3 ≤ n) (i : J) : 0 < height n i := by unfold height; omega
theorem posDouble (hn : 3 ≤ n) (i : J) (c : ℂ) (p : Wave) (hp : Square.upper p) :
    doublet (pole n i) c p = if p = pole n i then c else 0 := by
  have h : p ≠ -pole n i := by
    intro e; subst p; have := posPole hn i; simp [Square.upper,pole] at hp; omega
  simp [doublet,h]
theorem smoothZ (hn : 3 ≤ n) (hu : Weight j u) (z : Z sizes) :
    Mass u (vertical n z) (zm (shell n) j z) := by
  refine Mass.sum (f := fun i => doublet (pole n i) (ampV n z i))
     (A := fun i => shell n i ^j * ‖z i‖^2) ?_ ?_
  · intro i
    apply axial (posPole hn i) hu (by simp [energy,shell]) (z i)
    intro p hp
    rw [posDouble hn _ _ p hp]; rfl
  · intro p hp i k a b
    rw [posDouble hn _ _ _ hp] at a b
    have e : p = pole n i := by by_contra h; simp [h] at a
    have f : p = pole n k := by by_contra h; simp [h] at b
    have t := e.symm.trans f
    simp [pole,height] at t
    exact Fin.ext t
end XL.NS
end

/- AllMass -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

variable {u : Test} {j : ℕ} {n K : ℤ} {m : ℕ} {ν : ℝ}
def loc (t : ℤ) (p : Wave) := (p.1 = -1 ∨ p.1 = 1) ∧ p.2 = t
theorem xLoc {p : Wave} (x : V) (hp : Square.upper p) (e : ¬loc 1 p) : Xmap p x = 0 := by
  obtain ⟨a,b⟩ := p
  simp [loc,Square.upper] at e hp
  simp only [Xmap,row,Prod.mk.injEq]; split_ifs <;> first | omega | simp
theorem yLoc (hn : 3 ≤ n) {p : Wave} (x : V) (hp : Square.upper p) (e : ¬loc (n-1) p) :
    Ymap n p x = 0 := by
  obtain ⟨a,b⟩ := p
  simp [loc,Square.upper] at e hp
  simp only [Ymap,row,Prod.mk.injEq]; split_ifs <;> first | omega | simp
theorem addXY (hn : 3 ≤ n) (hu : Weight j u) {w : Field} {a : ℝ} (h : Mass u w a)
    (hz : ∀ p, Square.upper p → loc 1 p ∨ loc (n-1) p → w p = 0) (x y : V) :
    Mass u (fun p => w p + Xmap p x + Ymap n p y) (a + 2^j*‖x‖^2 + B n^j*‖y‖^2) := by
  refine (h.add (massX hu x) ?_).add (massY hn hu y) ?_
  · intro p hp
    by_cases e : loc 1 p
    · exact .inl (hz p hp (.inl e))
    exact .inr (xLoc x hp e)
  · intro p hp
    by_cases e : loc (n-1) p
    · left; rw [hz p hp (.inr e),xLoc x hp (by unfold loc at e ⊢; omega),add_zero]
    exact .inr (yLoc hn y hp e)

theorem finiteMass (hn : 3 ≤ n) (hk : n ≤ K) (hu : Weight j u) (hv : 0 < ν)
    (I : ℝ) (x : Square.Space K n) : Mass u (finite K n I x)
    (((n:ℝ)^2)^j * I^2 + (Square.flow K n hn hk ν I hv).mom j x) := by
  have zero (p : Wave) (hp : Square.upper p) (e : reserved K n p) (ne : p ≠ force n) :
      background K n I x.2.2.2 p = 0 := by
    have ho : p ∉ others K n := by simp [others,e]
    simp [background,hp,upperCoeff,ne,ho]
  have h := addXY hn hu (finiteRest K hn hu I x.2.2.2) (by
    intro p hp e
    apply zero p hp
    · exact .inr (.inl (by unfold loc at e; tauto))
    · intro he; subst p; simp [loc,force] at e) x.1 x.2.1
  have h' := h.add (finiteZ (hn.trans hk) hu x.2.2.1) (by
    intro p hp
    by_cases e : ∃ i, line i K p
    · left
      obtain ⟨i,hi⟩ := e
      have ne : p ≠ force n := by intro he; subst p; simp [line,force] at hi; omega
      have l : ∀ t, ¬loc t p := by intro t; unfold line at hi; unfold loc; omega
      rw [zero p hp (.inr (.inr ⟨i,hi⟩)) ne,xLoc _ hp (l _),yLoc hn _ hp (l _),add_zero,add_zero]
    · right
      exact Finset.sum_eq_zero (fun i _ => by rw [Zsupp K i p (fun he => e ⟨i,he⟩)]; rfl))
  convert h' using 1 <;> try rfl
  simp only [Square.flow,build,Model.mom]; ring
theorem smoothMass (hn : 3 ≤ n) (hm : 12 ≤ m) (hu : Weight j u) (hj : j ≤ 3) (hv : 0 < ν)
    (I : ℝ) (x : PDE.Space n) : Mass u (smooth n m I x)
    (((n:ℝ)^2)^j * I^2 + (PDE.flow n hn m ν I hv).mom j x) := by
  have zero (p : Wave) (hp : Square.upper p) (e : special n p) (ne : p ≠ force n) :
      PDE.bg n m I x.2.2.2 p = 0 := by simp [PDE.bg,hp,posCoeff,ne,e]
  have h := addXY hn hu (smoothRest hn hm hu hj I x.2.2.2) (by
    intro p hp e
    apply zero p hp
    · exact .inr (.inl (by unfold loc at e; tauto))
    · intro he; subst p; simp [loc,force] at e) x.1 x.2.1
  have h' := h.add (smoothZ hn hu x.2.2.1) (by
    intro p hp
    by_cases e : ∃ i, p = pole n i
    · left
      obtain ⟨i,rfl⟩ := e
      have ne : pole n i ≠ force n := by simp [force,pole,height]; omega
      have l : ∀ t, ¬loc t (pole n i) := by simp [loc,pole]
      rw [zero _ hp (.inr (.inr ⟨rfl,i,rfl⟩)) ne,xLoc _ hp (l _),yLoc hn _ hp (l _),add_zero,add_zero]
    · right
      exact Finset.sum_eq_zero (fun i _ => by rw [posDouble hn _ _ _ hp,ite_eq_right (fun he => e ⟨i,he⟩)]))
  convert h' using 1 <;> try rfl
  simp only [PDE.flow,Model.mom]; ring
end XL.NS
end

/- Connect -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

variable {n K : ℤ} {m : ℕ} {ν I T R C : ℝ} {A : Set Wave}
    {k : J → ℕ} {W : Type}
def Ready (M : Model k W) (n : ℤ) (I : ℝ) (s : Modes) (y : State k W) :=
  hidden n s = M.output y ∧
  report n s = (I,I^2+M.mom 0 y,(n:ℝ)^2*I^2+M.mom 1 y,(n:ℝ)^4*I^2+M.mom 2 y)
theorem initReady {M : Model k W} {s : Modes} {y : State k W}
    (hn : 3 ≤ n) (hf : force n ∈ A) (hT : 0 < T) (h : Sol s A n ν T C)
    (hi : inject n (s.w 0) = I)
    (hm : ∀ j ≤ 3, ∀ u, Weight j u → Mass u (s.w 0) (((n:ℝ)^2)^j * I^2 + M.mom j y))
    (hH : (M.output y).1 = 1/2 - ν*(n:ℝ)^2*I + rawH n (s.w 0))
    (hP : (M.output y).2 = (n:ℝ)^4*I - 2*ν*(n:ℝ)^6*I^2 + rawT (s.w 0) - 2*ν*M.mom 3 y) :
    Ready M n I s y := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have em (j : ℕ) (hj : j ≤ 3) {u : Test} (hu : Weight j u) :=
    (hm j hj u hu).eval hu (h.real 0 ht) (h.mean 0 ht)
  constructor
  · apply Prod.ext
    · change inject n (s.v 0) = _
      rw [h.eqn 0 ht,balI (h.u0 _ ht) hn hf,hi,hH]
    · change pairing energy (s.w 0) (s.v 0) = _
      rw [h.eqn 0 ht,balP (h.u0 _ ht) (h.real _ ht) (h.supp _ ht) (h.mean _ ht) hn,
        em 3 (by decide) wq,hi,hP]
      ring
  · simp only [report,Modes.obs,hi,em 0 (by decide) wi,em 1 (by decide) wu,
      em 2 (by decide) we,pow_zero,pow_one,one_mul,←pow_mul]

theorem finiteReady (hn : 3 ≤ n) (hk : n ≤ K) (hv : 0 < ν)
    {s : Modes} {y : Square.Space K n} (hT : 0 < T) (h : Sol s (↑(grid K)) n ν T C)
    (init : s.w 0 = finite K n I y) :
    Ready (Square.flow K n hn hk ν I hv) n I s y := by
  have hf : force n ∈ grid K := by simp [force,grid]; omega
  have hs := h.supp 0 ⟨le_rfl,hT.le⟩
  refine initReady hn hf hT h (by rw [init,finiteI hn hk]) ?_ ?_ ?_
  · intro j _ u hu; rw [init]; exact finiteMass hn hk hu hv I y
  · rw [finiteH hs,init]
    exact orderedInjection hn hk ν I hv y.1 y.2.1 y.2.2.1 y.2.2.2
  · rw [finiteT hs,init]; rfl
theorem smoothReady (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν)
    {s : Modes} {y : PDE.Space n} (hT : 0 < T) (h : Sol s univ n ν T C)
    (init : s.w 0 = smooth n m I y) :
    Ready (PDE.flow n hn m ν I hv) n I s y := by
  refine initReady hn (mem_univ _) hT h (by rw [init,smoothI hn]) ?_ ?_ ?_
  · intro j hj u hu; rw [init]; exact smoothMass hn hm hu hj hv I y
  · rw [init]; exact smoothH hn hm hv I y
  · rw [init,smoothT hn hm]
    simp only [Model.output,PDE.flow,transfer]; ring

theorem sameReport {M : Model k W} {x y : State k W} {s t : Modes}
    (hx : Ready M n I s x) (hy : Ready M n I t y) :
    report n t = report n s ↔ M.report y = M.report x := by
  rw [hx.2,hy.2]
  simp only [Prod.mk.injEq,add_right_inj,true_and]
  constructor
  · rintro ⟨a,b,c⟩
    funext j
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) j with rfl|rfl|rfl
    exact a
    exact b
    exact c
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
end XL.NS
end

/- BoxesNS -/
noncomputable section
namespace XL.Square
open Real Set MeasureTheory
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
variable {K n : ℤ} {x : Space K n}
theorem squareBox (hn : 3 ≤ n) (hk : n ≤ K) {ν : ℝ} (hv : 0 < ν) (h : Shear x) :
    ∃ c : Code.Pair, ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (flow K n hn hk ν 0 hv).reachable x δ ⊆ Code.box c (C*δ^2) := by
  let M := flow K n hn hk ν 0 hv
  obtain ⟨a,ha,ha'⟩ := injSmall h
  have cp : G x 2 (centered ν) := (Tsmall h).add ((excessSmall h).scale _)
  obtain ⟨b,hb,hb'⟩ := cp
  let c := -2*ν*(14*M.mom 2 x - 49*M.mom 1 x + 36*M.mom 0 x)
  refine ⟨(1/2,c),a+b+1,by positivity,fun δ hδ h1 => ?_⟩
  let U := Icc (1/2-a*δ^2) (1/2+a*δ^2)
  let W := Icc (c-b*δ^2) (c+b*δ^2)
  have incl : M.reachable x δ ⊆ U ×ˢ W := by
    rintro _ ⟨y,⟨he,hd⟩,rfl⟩
    have hu := ha' δ hδ h1 y hd
    have hw := hb' δ hδ h1 y hd
    rw [Real.norm_eq_abs] at hu hw
    have eq1 : (M.output y).1 = 1/2+inj y := by
      simp only [M,flow,build,Model.output,horizontal,inj]
      ring
    have eq2 : (M.output y).2 = c+centered ν y := by
      have e0 : M.mom 0 y = M.mom 0 x := congrFun he 0
      have e1 : M.mom 1 y = M.mom 1 x := congrFun he 1
      have e2 : M.mom 2 y = M.mom 2 x := congrFun he 2
      have ex : excess y = M.mom 3 y - 14*M.mom 2 y + 49*M.mom 1 y - 36*M.mom 0 y :=
        excessId hn hk hv y
      rw [e0,e1,e2] at ex
      unfold c centered
      rw [ex]
      change (n:ℝ)^4*0 - 2*ν*(n:ℝ)^6*0^2 + Tsum K (fun p => wave p y) - 2*ν*M.mom 3 y = _
      ring
    constructor
    · rw [eq1]
      exact ⟨by linarith [(abs_le.mp hu).1],by linarith [(abs_le.mp hu).2]⟩
    · rw [eq2]
      exact ⟨by linarith [(abs_le.mp hw).1],by linarith [(abs_le.mp hw).2]⟩
  intro p hp
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := incl hp
  have hh : 0 ≤ a*δ^2 := by positivity
  have hh' : 0 ≤ b*δ^2 := by positivity
  dsimp only [Code.box,Set.mem_prod,Set.mem_Icc]
  constructor <;> constructor <;> linarith [sq_nonneg δ]
end XL.Square
end
noncomputable section
namespace XL.PDE
open Real Set MeasureTheory
set_option maxHeartbeats 1800000
variable {n : ℤ} {m : ℕ}
theorem pdeBox (hn : 3 ≤ n) (hm : 12 ≤ m) {ν : ℝ} (hv : 0 < ν)
    (z : Z sizes) (hz : z 3 = 0) :
    ∃ c : Code.Pair, ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (flow n hn m ν 0 hv).reachable (center n z) δ ⊆ Code.box c (C*δ^2) := by
  let M := flow n hn m ν 0 hv
  let x := center n z
  obtain ⟨a,ha,ha'⟩ := smallH n hm z
  let P := fun y : Space n => tr m y + (-2*ν) * remainderQ m y
  have cp : G x 2 P := (smallT hn hm z).add ((smallQ n hm z hz).scale _)
  obtain ⟨b,hb,hb'⟩ := cp
  let c := -2*ν*(coefA (shell n)*M.mom 2 x - coefB (shell n)*M.mom 1 x + coefC (shell n)*M.mom 0 x)
  refine ⟨(1/2,c),a+b+1,by positivity,fun δ hδ h1 => ?_⟩
  let U := Icc (1/2-a*δ^2) (1/2+a*δ^2)
  let W := Icc (c-b*δ^2) (c+b*δ^2)
  have incl : M.reachable x δ ⊆ U ×ˢ W := by
    rintro _ ⟨y,⟨he,hd⟩,rfl⟩
    have hu := ha' δ hδ h1 y hd
    have hw := hb' δ hδ h1 y hd
    rw [Real.norm_eq_abs] at hu hw
    have eq1 : (M.output y).1 = 1/2+injection m y := by
      simp only [M,flow,Model.output,horizontal,injection,zl,LinearMap.zero_apply,Finset.sum_const_zero]
      ring
    have eq2 : (M.output y).2 = c+P y := by
      have e0 : M.mom 0 y = M.mom 0 x := congrFun he 0
      have e1 : M.mom 1 y = M.mom 1 x := congrFun he 1
      have e2 : M.mom 2 y = M.mom 2 x := congrFun he 2
      have ex : remainderQ m y = M.mom 3 y - coefA (shell n)*M.mom 2 y +
          coefB (shell n)*M.mom 1 y - coefC (shell n)*M.mom 0 y := eliminate hn m hv y
      rw [e0,e1,e2] at ex
      unfold c P
      rw [ex]
      change (n:ℝ)^4*0 - 2*ν*(n:ℝ)^6*0^2 + rawT (main m y) +
          zl (vert n (main m y)) y.2.2.1 - 2*ν*M.mom 3 y = _
      unfold tr
      ring
    constructor
    · rw [eq1]
      exact ⟨by linarith [(abs_le.mp hu).1],by linarith [(abs_le.mp hu).2]⟩
    · rw [eq2]
      exact ⟨by linarith [(abs_le.mp hw).1],by linarith [(abs_le.mp hw).2]⟩
  intro p hp
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := incl hp
  have hh : 0 ≤ a*δ^2 := by positivity
  have hh' : 0 ≤ b*δ^2 := by positivity
  dsimp only [Code.box,Set.mem_prod,Set.mem_Icc]
  constructor <;> constructor <;> linarith [sq_nonneg δ]
end XL.PDE

end

/- PolyNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

def blend3 (t a b c d : ℝ) :=
  a + t*((1+t)*(2-t)/2*(b-a) - (1-t)*(2-t)/6*(c-a) + (t^2-1)/6*(d-a))
def atLine (x z : Field) (t : ℝ) : Field := fun p => x p + t • z p
def Cubic (f : Field → ℝ) := ∀ x z : Field, ∀ t : ℝ,
  decay x → decay (atLine x z 1) → decay (atLine x z (-1)) → decay (atLine x z 2) →
  f (atLine x z t) = blend3 t (f x) (f (atLine x z 1)) (f (atLine x z (-1))) (f (atLine x z 2))
variable {f g : Field → ℝ}
theorem Cubic.plus (hf : Cubic f) (hg : Cubic g) : Cubic (fun w => f w+g w) := by
  intro x z t a b c d
  dsimp only
  rw [hf x z t a b c d,hg x z t a b c d]; unfold blend3; ring
theorem Cubic.scale (hf : Cubic f) (a : ℝ) : Cubic (fun w => a*f w) := by
  intro x z t h b c d
  dsimp only
  rw [hf x z t h b c d]; unfold blend3; ring
theorem Cubic.constant (a : ℝ) : Cubic (fun _ => a) := by
  intros x z t _ _ _ _; simp [blend3]
theorem Cubic.series {ι : Type} (F : Field → ι → ℝ)
    (hs : ∀ w, decay w → Summable (F w))
    (hf : ∀ p, Cubic (fun w => F w p)) : Cubic (fun w => ∑' i, F w i) := by
  intro x z t a b c d
  have H := (hs x a).hasSum
  have S := H.add ((((((hs _ b).hasSum.sub H).mul_left ((1+t)*(2-t)/2)).sub
    (((hs _ c).hasSum.sub H).mul_left ((1-t)*(2-t)/6))).add
      (((hs _ d).hasSum.sub H).mul_left ((t^2-1)/6))).mul_left t)
  unfold blend3
  rw [← S.tsum_eq]
  exact tsum_congr fun p => hf p x z t a b c d
theorem poly3 (a b c d e g t : ℝ) :
    (a+t*b)*(c+t*d)*(e+t*g) = blend3 t (a*c*e) ((a+1*b)*(c+1*d)*(e+1*g))
    ((a+(-1)*b)*(c+(-1)*d)*(e+(-1)*g)) ((a+2*b)*(c+2*d)*(e+2*g)) := by
  unfold blend3; ring
theorem realTri (p q r : Wave) (l m k : ℂ →ₗ[ℝ] ℝ) :
    Cubic (fun w => l (w p)*m (w q)*k (w r)) := by
  intro x z t _ _ _ _
  simp only [atLine,map_add,map_smul,smul_eq_mul]
  exact poly3 _ _ _ _ _ _ _
theorem realPair (p q : Wave) (l k : ℂ →ₗ[ℝ] ℝ) :
    Cubic (fun w => l (w p)*k (w q)) := by
  intro x z t _ _ _ _
  simp only [atLine,map_add,map_smul,smul_eq_mul]
  simpa only [mul_zero,add_zero,mul_one] using poly3 (l (x p)) (l (z p)) (k (x q)) (k (z q)) 1 0 t
theorem Cubic.minus (hf : Cubic f) (hg : Cubic g) : Cubic (fun w => f w-g w) := by
  simpa only [neg_one_mul,←sub_eq_add_neg] using hf.plus (hg.scale (-1))
theorem cubicH (n : ℤ) : Cubic (rawH n) := by
  refine Cubic.series (fun a p => -(kernel p (force n-p)/(n:ℝ)) * (a p*a (force n-p)).re)
    (fun _ h => sumH h n) ?_
  intro p
  simp only [Complex.mul_re]
  exact ((realPair p (force n-p) Complex.reLm Complex.reLm).minus
    (realPair p (force n-p) Complex.imLm Complex.imLm)).scale _
theorem cubicT : Cubic rawT := by
  refine Cubic.series (fun a => tri energy a a a) (fun _ h => sumT h) ?_
  rintro ⟨p,q⟩
  let r := -(p+q)
  have H := ((realTri p q r Complex.reLm Complex.reLm Complex.reLm).minus
    (realTri p q r Complex.imLm Complex.imLm Complex.reLm)).minus
    ((realTri p q r Complex.reLm Complex.imLm Complex.imLm).plus
    (realTri p q r Complex.imLm Complex.reLm Complex.imLm))
  simp only [tri,Complex.mul_re,Complex.mul_im,sub_mul,add_mul]
  exact H.scale _
theorem cubicQ : Cubic (moment squareW) := by
  have h : Cubic (fun a => ∑' p, dot squareW a a p) := by
    refine Cubic.series (fun a => dot squareW a a) ?_ ?_
    · rintro w ⟨C,_,hw⟩; exact sumDot (C:=C) lq hw hw
    · intro p
      simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
      exact ((realPair p p Complex.reLm Complex.reLm).plus
        (realPair p p Complex.imLm Complex.imLm)).scale _
  change Cubic (fun w => moment squareW w)
  simpa only [moment,pairing,div_eq_inv_mul] using h.scale (2:ℝ)⁻¹
theorem blendBound {t a b c d R : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : |a| ≤ R)
    (hb : |b| ≤ R) (hc : |c| ≤ R) (hd : |d| ≤ R) :
    |blend3 t a b c d - a| ≤ t*(12*R) := by
  have h := ht.1
  have H := ht.2
  have e : 0 ≤ R := (abs_nonneg _).trans ha
  have aux (x f : ℝ) (hx : |x| ≤ R) (hf : |f| ≤ 2) : |f*(x-a)| ≤ 2*(2*R) := by
    rw [abs_mul]
    exact mul_le_mul hf ((abs_sub _ _).trans (by linarith)) (by positivity) (by norm_num)
  rw [blend3,add_sub_cancel_left,abs_mul,abs_of_nonneg h]
  apply mul_le_mul_of_nonneg_left _ h
  have h1 := aux b ((1+t)*(2-t)/2) hb (by rw [abs_le]; constructor <;> nlinarith)
  have h2 := aux c ((1-t)*(2-t)/6) hc (by rw [abs_le]; constructor <;> nlinarith)
  have h3 := aux d ((t^2-1)/6) hd (by rw [abs_le]; constructor <;> nlinarith)
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  linarith
end XL.NS
end

/- LinesNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

def Along {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : B → Field) :=
  ∀ x z, ∃ d : Field, ∀ t : ℝ, f (x+t • z) = atLine (f x) d t

theorem finiteLine (K n : ℤ) (I : ℝ) : Along (finite K n I) := by
  intro x z
  refine ⟨finite K n 0 z,?_⟩
  intro t
  have hh (p : Wave) : upperCoeff K n I (x.2.2.2 + t • z.2.2.2) p =
      upperCoeff K n I x.2.2.2 p + t • upperCoeff K n 0 z.2.2.2 p := by
    unfold upperCoeff; split_ifs <;> simp [Complex.real_smul] <;> ring
  have hb (p : Wave) : background K n I (x.2.2.2 + t • z.2.2.2) p =
      background K n I x.2.2.2 p + t • background K n 0 z.2.2.2 p := by
    unfold background; split_ifs <;> simp [hh,Complex.real_smul]
  funext p
  simp only [atLine,finite,field,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    hb,map_add,map_smul,Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,smul_add,Finset.smul_sum]
  abel
theorem smoothLine (n : ℤ) (m : ℕ) (I : ℝ) : Along (smooth n m I) := by
  intro x z
  refine ⟨smooth n m 0 z,?_⟩
  intro t
  have hh (p : Wave) : posCoeff n m I (x.2.2.2 + t • z.2.2.2) p =
      posCoeff n m I x.2.2.2 p + t • posCoeff n m 0 z.2.2.2 p := by
    unfold posCoeff; split_ifs <;> simp [Complex.real_smul] <;> ring
  have hb (p : Wave) : PDE.bg n m I (x.2.2.2 + t • z.2.2.2) p =
      PDE.bg n m I x.2.2.2 p + t • PDE.bg n m 0 z.2.2.2 p := by
    unfold PDE.bg; split_ifs <;> simp [hh,Complex.real_smul]
  have hv (p : Wave) : vertical n (x.2.2.1 + t • z.2.2.1) p =
      vertical n x.2.2.1 p + t • vertical n z.2.2.1 p := by
    unfold vertical
    rw [Finset.smul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have lin : ampV n (x.2.2.1 + t • z.2.2.1) i = ampV n x.2.2.1 i + t • ampV n z.2.2.1 i := by
      change √(shell n i) • pair 2 0 ((x.2.2.1 i : E 2) + t • (z.2.2.1 i : E 2)) = √(shell n i) • pair 2 0 (x.2.2.1 i) + t • (√(shell n i) • pair 2 0 (z.2.2.1 i))
      erw [map_add,map_smul,smul_add,smul_comm (√(shell n i)) t]
    simp only [doublet,lin]
    split_ifs <;> simp [Complex.real_smul] ; ring
  funext p
  simp only [atLine,smooth,ansatz,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    hb,hv,map_add,map_smul,smul_add]
  abel
end XL.NS
end

/- RadiusNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {A : Set Wave}
    {x : B} {n : ℤ} {ν I T R C : ℝ} {s : B → Modes} {g : B → Field}

theorem radial {f : Field → ℝ} (hf : Cubic f) (hg : Along g) (hr : 0 < R)
    (bound : ∀ y, dist y x ≤ R → decay (g y) ∧ |f (g y)| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ R/2) {y : B} (hy : dist y x ≤ δ) :
    |f (g y) - f (g x)| ≤ 24*C/R * δ := by
  let v := (R/(2*δ)) • (y-x)
  let t := 2*δ/R
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; positivity,(div_le_one hr).mpr (by linarith)⟩
  have he : x+t • v = y := by
    unfold v t
    rw [smul_smul,show (2*δ/R)*(R/(2*δ)) = 1 by field_simp,one_smul]
    abel
  obtain ⟨d,h⟩ := hg x v
  have hv : ‖v‖ ≤ R/2 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans (by field_simp; linarith)
  have aux (b : ℝ) (hb : |b| ≤ 2) :
      decay (atLine (g x) d b) ∧ |f (atLine (g x) d b)| ≤ C := by
    rw [← h]
    apply bound
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hb hv (norm_nonneg _) (by norm_num)).trans (by linarith)
  have h0 := bound x (by simpa using hr.le)
  have h1 := aux 1 (by norm_num)
  have h2 := aux (-1) (by norm_num)
  have h3 := aux 2 (by norm_num)
  rw [← he,h,hf _ _ _ h0.1 h1.1 h2.1 h3.1]
  exact (blendBound ht h0.2 h1.2 h2.2 h3.2).trans (le_of_eq (by unfold t; ring))

theorem radialBox (F : Family s A n ν T C R x) (hn : 3 ≤ n) (hf : force n ∈ A)
    (hg : Along g) (init : ∀ y, dist y x ≤ R → (s y).w 0 = g y)
    (hi : ∀ y, inject n (g y) = I) :
    ∃ L : ℝ, 0 < L ∧ ∀ δ : ℝ, 0 < δ → δ ≤ R/2 → ∀ y, dist y x ≤ δ →
      hidden n (s y) ∈ Code.box (hidden n (s x)) (L*δ) := by
  let f := fun w => 1/2 - ν*(n:ℝ)^2*I + rawH n w
  let l := fun w => (n:ℝ)^4*I + rawT w - 2*ν*moment squareW w
  have cf : Cubic f := (Cubic.constant _).plus (cubicH _)
  have cl : Cubic l := ((Cubic.constant _).plus cubicT).minus (cubicQ.scale _)
  let M := |C|/n + |∑' p, major C p| + 1
  have hp := fp hn
  have hm : 0 < M := by unfold M; positivity
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,F.time.le⟩
  have aux (y : B) (hy : dist y x ≤ R) :
      hidden n (s y) = (f (g y),l (g y)) ∧ decay (g y) ∧ |f (g y)| ≤ M ∧ |l (g y)| ≤ M := by
    have H := F.sol y hy
    have b := H.u0 0 ht
    have v := H.u1 0 ht
    have he : hidden n (s y) = (f (g y),l (g y)) := by
      have ei : inject n ((s y).w 0) = I := by rw [init y hy,hi]
      simp only [hidden,Modes.obs,H.eqn 0 ht,balI b hn hf,balP b (H.real 0 ht) (H.supp 0 ht)
        (H.mean 0 ht) hn,ei,f,l,←init y hy]
    refine ⟨he,by rw [←init y hy]; exact b.dec,?_⟩
    have ef : (hidden n (s y)).1 = f (g y) := congrArg Prod.fst he
    have el : (hidden n (s y)).2 = l (g y) := congrArg Prod.snd he
    rw [←ef,←el]
    constructor
    · change |inject n ((s y).v 0)| ≤ _
      rw [inject,abs_div,abs_neg,abs_of_pos hp]
      have hv : ‖(s y).v 0 (force n)‖ ≤ |C| := by
        exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (L1 _))).trans
          ((v _).trans (le_abs_self _))
      refine (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hv) hp.le).trans ?_
      unfold M; linarith [abs_nonneg (∑' p, major C p)]
    · change |pairing energy ((s y).w 0) ((s y).v 0)| ≤ _
      rw [←Real.norm_eq_abs,pairing]
      refine (norm_tsum_le_tsum_norm (sumDot ge.lite b v).norm).trans
        (((sumDot ge.lite b v).norm.tsum_le_tsum (dotBound ge.lite b v) (sumMajor C)).trans ?_)
      unfold M; linarith [le_abs_self (∑' p, major C p),show 0 ≤ |C|/(n:ℝ) by positivity]
  refine ⟨24*M/R,by have := F.radius; positivity,?_⟩
  intro δ hδ hd y hy
  rw [(aux y (by linarith)).1,(aux x (by simpa using F.radius.le)).1]
  exact Code.inside (radial cf hg F.radius (fun a h => ⟨(aux a h).2.1,(aux a h).2.2.1⟩) hδ hd hy)
    (radial cl hg F.radius (fun a h => ⟨(aux a h).2.1,(aux a h).2.2.2⟩) hδ hd hy)
end XL.NS
end

/- CodingNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

open MeasureTheory
def alternatives {B : Type} [MetricSpace B] (n : ℤ) (s : B → Modes) (x : B) (δ : ℝ) :=
  {y | report n (s y) = report n (s x) ∧ dist y x ≤ δ}
def imageU {B : Type} [MetricSpace B] (n : ℤ) (s : B → Modes) (x : B) (δ : ℝ) :=
  (fun y => hidden n (s y)) '' alternatives n s x δ
/-- Uniform performance for actual energy and enstrophy paths. The index e controls the
constructive grid upper bound. The lower bound has the same exponent at e = 2. -/
def Law {B : Type} [MetricSpace B] (e : ℕ) (n : ℤ) (ν : ℝ) (s : B → Modes) (x : B) :=
  ∃ c L ρ : ℝ, 0 < c ∧ 0 < L ∧ 0 < ρ ∧
  ∀ δ h : ℝ, 0 < δ → δ ≤ ρ → 0 < h → h ≤ ρ →
   let S := alternatives n s x δ
   let Y := forecast s
   let a := (n:ℝ)^2
   let v := 2*ν
   ENNReal.ofReal (c*δ^4) ≤ volume (imageU n s x δ) ∧
   (∀ {ι : Type} [Fintype ι] (D : ι → Code.Path), Code.Reliable S Y h D →
     min 1 (c/(2*Code.gain a v)^2)/4 * (1+δ^2/h)^2 ≤ (Fintype.card ι : ℝ)) ∧
   ∃ m : ℕ, (m:ℝ) ≤ (2+2*(L*δ^e)/Code.step a v h)^2 ∧
     ∃ D : Fin m → Code.Path, Code.Reliable S Y h D

variable {n K : ℤ} {m : ℕ} {ν I T R C : ℝ} {A : Set Wave}
    {k : J → ℕ} {W : Type} [MetricSpace W]
theorem combine {M : Model k W} {x : State k W} {s : State k W → Modes}
    (F : Family s A n ν T C R x) (hn : 3 ≤ n) (hv : 0 < ν)
    (ready : ∀ y, dist y x ≤ R → Ready M n I (s y) y)
    (area : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ M.Lower x c d)
    {e : ℕ} (box : ∃ p : Code.Pair, ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      ∀ δ, 0 < δ → δ ≤ r → M.reachable x δ ⊆ Code.box p (L*δ^e)) :
    Law e n ν s x := by
  obtain ⟨c,d,hc,hd,lo⟩ := area
  obtain ⟨p,L,r,hL,hr,bound⟩ := box
  have hx := ready x (by simpa using F.radius.le)
  obtain ⟨b,hb,exp⟩ := expansion F hn (r := M.report) (U := M.output)
    (fun y h => (ready y h).1) (fun y h => (sameReport hx (ready y h)).mpr)
  let ρ := min R (min b (min d r))
  refine ⟨c,L,ρ,hc,hL,lt_min F.radius (lt_min hb (lt_min hd hr)),?_⟩
  intro δ h hp hs hh ht
  have hR : δ ≤ R := hs.trans (min_le_left _ _)
  have he : δ ≤ b ∧ δ ≤ d ∧ δ ≤ r := by
    simp only [←le_min_iff]; exact hs.trans (min_le_right _ _)
  have hS : alternatives n s x δ = fiber M.report x δ := by
    ext y
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨(sameReport hx (ready y (h2.trans hR))).mp h1,h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(sameReport hx (ready y (h2.trans hR))).mpr h1,h2⟩
  have hU : imageU n s x δ = M.reachable x δ := by
    rw [imageU,hS]
    exact Set.image_congr fun y hy => (ready y (hy.2.trans hR)).1
  have E := exp δ h he.1 hh (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
  dsimp only
  rw [hU,hS]
  refine ⟨lo δ hp he.2.1,?_,Code.upper hh (by positivity : 0 ≤ L*δ^e) E p ?_⟩
  · intro ι _ D good
    have H := good x ⟨rfl,by simpa using hp.le⟩
    let : Nonempty ι := ⟨H.choose⟩
    exact Code.messageRate (by positivity : 0 < 2*ν) hh (lo δ hp he.2.1) E good
  · intro y hy
    exact bound δ hp he.2.2 ⟨y,hy,rfl⟩

theorem linearBox {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : Model k U} {x : State k U} {s : State k U → Modes} {g : State k U → Field}
    (F : Family s A n ν T C R x) (hn : 3 ≤ n) (hf : force n ∈ A)
    (hg : Along g) (init : ∀ y, dist y x ≤ R → (s y).w 0 = g y)
    (hi : ∀ y, inject n (g y) = I)
    (ready : ∀ y, dist y x ≤ R → Ready M n I (s y) y) :
    ∃ p : Code.Pair, ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      ∀ δ, 0 < δ → δ ≤ r → M.reachable x δ ⊆ Code.box p (L*δ^1) := by
  obtain ⟨L,hL,h⟩ := radialBox F hn hf hg init hi
  refine ⟨hidden n (s x),L,R/2,hL,half_pos F.radius,?_⟩
  rintro δ hp hd _ ⟨y,⟨_,hy⟩,rfl⟩
  rw [←(ready y (by linarith)).1,pow_one]
  exact h δ hp hd y hy

theorem galerkin (hn : 3 ≤ n) (hk : n ≤ K) (hv : 0 < ν)
    {x : Square.Space K n} {s : Square.Space K n → Modes}
    (hx : (Square.flow K n hn hk ν I hv).report x ∈ interior (range (Square.flow K n hn hk ν I hv).report))
    (F : Family s (↑(grid K)) n ν T C R x)
    (init : ∀ y, dist y x ≤ R → (s y).w 0 = finite K n I y) :
    Law 1 n ν s x := by
  have h := fun y hy => finiteReady hn hk hv F.time (F.sol y hy) (init y hy)
  exact combine F hn hv h (quarticGalerkin K n hn hk ν I hv x hx)
    (linearBox F hn (by change force n ∈ grid K; simp [grid,force]; omega)
      (finiteLine K n I) init (finiteI hn hk I) h)

theorem navierStokes (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν)
    {x : PDE.Space n} {s : PDE.Space n → Modes}
    (hx : (PDE.flow n hn m ν I hv).report x ∈ interior (range (PDE.flow n hn m ν I hv).report))
    (F : Family s univ n ν T C R x)
    (init : ∀ y, dist y x ≤ R → (s y).w 0 = smooth n m I y) :
    Law 1 n ν s x := by
  have h := fun y hy => smoothReady hn hm hv F.time (F.sol y hy) (init y hy)
  exact combine F hn hv h (quarticSobolev n hn m hm ν I hv x hx)
    (linearBox F hn (mem_univ _) (smoothLine n m I) init (smoothI hn m I) h)
end XL.NS
end

/- SharpNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set
set_option maxHeartbeats 1500000
theorem sharpFinite (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K) (ν : ℝ) (hv : 0 < ν) :
    let M := Square.flow K n hn hk ν 0 hv
    ∃ x : Square.Space K n, M.report x ∈ interior (range M.report) ∧ Shear x ∧
      ∀ (T C R : ℝ) (s : Square.Space K n → Modes), Family s (↑(grid K)) n ν T C R x →
      (∀ y, dist y x ≤ R → (s y).w 0 = finite K n 0 y) → Law 2 n ν s x := by
  obtain ⟨x,hx,hi⟩ := interiorShear hn hk hv
  obtain ⟨p,L,hL,hb⟩ := squareBox hn hk hv hx
  refine ⟨x,hi,hx,?_⟩
  intro T C R s F init
  exact combine F hn hv (fun y h => finiteReady hn hk hv F.time (F.sol y h) (init y h))
    (quarticGalerkin K n hn hk ν 0 hv x hi) ⟨p,L,1,hL,zero_lt_one,hb⟩

theorem sharpFull (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m) (ν : ℝ) (hv : 0 < ν) :
    let M := PDE.flow n hn m ν 0 hv
    ∃ z : Z sizes, z 3 = 0 ∧ M.report (center n z) ∈ interior (range M.report) ∧
      ∀ (T C R : ℝ) (s : PDE.Space n → Modes), Family s univ n ν T C R (center n z) →
      (∀ y, dist y (center n z) ≤ R → (s y).w 0 = smooth n m 0 y) → Law 2 n ν s (center n z) := by
  let M := PDE.flow n hn m ν 0 hv
  obtain ⟨w,hw⟩ := dirs (M.adm 0) 0
  let a := shell n 0
  let b := shell n 1
  let c := shell n 2
  let v := triReport a b c
  let z := synth w a b c v
  have hz : z 3 = 0 := by simp [z,synth]
  have hd := increasing hn
  have ht : v ∈ PDE.region a b c := triInside hd.1 hd.2.1
  have hr := realize hn m hv w (fun i => (hw i).1)
  have hi : M.report (center n z) ∈ interior (range M.report) := by
    have eq : M.report (center n z) = v := hr v ht
    rw [eq]
    exact mem_interior.mpr ⟨PDE.region a b c,fun u hu => ⟨_,hr u hu⟩,openRegion a b c,ht⟩
  obtain ⟨p,L,hL,hb⟩ := pdeBox hn hm hv z hz
  refine ⟨z,hz,hi,?_⟩
  intro T C R s F init
  exact combine F hn hv (fun y h => smoothReady hn hm hv F.time (F.sol y h) (init y h))
    (quarticSobolev n hn m hm ν 0 hv _ hi) ⟨p,L,1,hL,zero_lt_one,hb⟩
end XL.NS
end

/- DecayNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

theorem complexSumDiff {ι : Type} {T : ℝ} {f d : ℝ → ι → ℂ} {b : ι → ℝ}
    (hb : Summable b) (hs : ∀ t ∈ Icc 0 T, Summable (f t))
    (hd : ∀ p t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => f s p) (d t p) (Icc 0 T) t)
    (hm : ∀ p t, t ∈ Icc 0 T → ‖d t p‖ ≤ b p)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∑' p, f s p) (∑' p, d t p) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun s p => slope (fun a => f a p) t s) (g := d t) hb
    (fun p => hasDerivWithinAt_iff_tendsto_slope.mp (hd p t ht))
  have ee : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, s ∈ Icc 0 T ∧ s ≠ t := self_mem_nhdsWithin
  have bound : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, ∀ p, ‖slope (fun a => f a p) t s‖ ≤ b p := by
    filter_upwards [ee] with s hst
    intro p
    rw [slope_def_module,norm_smul,norm_inv,inv_mul_eq_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hst.2))]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hd p) (hm p) (convex_Icc _ _) ht hst.1
  apply (h bound).congr'
  filter_upwards [ee] with s hst
  simp only [slope_def_module]
  rw [← (hs s hst.1).tsum_sub (hs t ht), ← ((hs s hst.1).sub (hs t ht)).tsum_const_smul]

def Dec (d : ℕ) (C : ℝ) (w : Field) := ∀ p, ‖w p‖ * L p ^ d ≤ C
def qterm (w v : Field) (k p : Wave) := (kernel p (k-p) : ℂ) * (w p*v (k-p))
def majorK (k p : Wave) := 1/L p^2 + 1/L (k-p)^2
def massK := 2 * ∑' p, 1/L p^2
theorem sumK (k : Wave) : HasSum (majorK k) massK := by
  rw [massK,two_mul]
  exact majorant.hasSum.add ((Equiv.subLeft k).hasSum_iff.mpr majorant.hasSum)
variable {d : ℕ} {a b : ℝ} {w v : Field}
theorem Dec.nn (h : Dec d a w) : 0 ≤ a := le_trans (by have := Lpos 0; positivity) (h 0)
theorem Dec.lower (h : Dec d a w) {e : ℕ} (he : e ≤ d) : Dec e a w :=
  fun p => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (L1 p) he) (norm_nonneg _)) (h p)
theorem lAdd (p q : Wave) : L (p+q) ≤ 4 * max (L p) (L q) := by
  refine le_trans (b := 2 * (L p + L q)) ?_ (by linarith [le_max_left (L p) (L q), le_max_right (L p) (L q)])
  simp only [L,energy,Prod.fst_add,Prod.snd_add,Int.cast_add]
  nlinarith [sq_nonneg ((p.1:ℝ)-q.1),sq_nonneg ((p.2:ℝ)-q.2)]
theorem kb (hd : 2 ≤ d) (p q : Wave) :
    L (p+q)^d ≤ 4^d * ((1/L p^2 + 1/L q^2)*(L p^d*L q^d)) := by
  have hp := Lpos p
  have hq := Lpos q
  refine (pow_le_pow_left₀ (Lpos _).le (lAdd p q) d).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  rcases le_total (L p) (L q) with h|h
  · rw [max_eq_right h]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (L1 p) hd) (by positivity)
  · rw [max_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (L1 q) hd) (by positivity)

def scaleK (d : ℕ) (a b : ℝ) := 2*4^d*a*b
theorem qbound (hd : 2 ≤ d) (hw : Dec (d+1) a w) (hv : Dec (d+1) b v) (k p : Wave) :
    ‖qterm w v k p‖ * L k^d ≤ scaleK d a b * majorK k p := by
  let q := k-p
  have hp := Lpos p
  have hq := Lpos q
  have hk := Lpos k
  have he : L k^d ≤ 4^d * (majorK k p*(L p^d*L q^d)) := by
    have H := kb hd p q
    rw [show p+q = k by unfold q; abel] at H
    exact H
  rw [qterm,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (kernelBound p q) (by positivity))
    he (by positivity) (by positivity)).trans ?_
  have h := mul_le_mul (hw p) (hv q) (by positivity) hw.nn
  have hm : 0 ≤ majorK k p := by unfold majorK; unfold q at hq; positivity
  calc
    _ = (2*4^d*majorK k p)*((‖w p‖*L p^(d+1))*(‖v q‖*L q^(d+1))) := by
      unfold q; simp only [pow_succ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*4^d*majorK k p)).trans
      (le_of_eq (by unfold scaleK; ring))
theorem qplain (hd : 2 ≤ d) (hw : Dec (d+1) a w) (hv : Dec (d+1) b v) (k p : Wave) :
    ‖qterm w v k p‖ ≤ scaleK d a b * majorK k p :=
  (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (L1 _))).trans (qbound hd hw hv k p)
theorem qsum (hd : 2 ≤ d) (hw : Dec (d+1) a w) (hv : Dec (d+1) b v) (k : Wave) :
    Summable (qterm w v k) :=
  Summable.of_norm_bounded ((sumK k).summable.mul_left _) (qplain hd hw hv k)
def quad (A : Set Wave) (w v : Field) : Field := project A (fun k => ∑' p, qterm w v k p)
theorem qdec (A : Set Wave) (hd : 2 ≤ d) (hw : Dec (d+1) a w) (hv : Dec (d+1) b v) :
    Dec d (scaleK d a b * massK) (quad A w v) := by
  intro k
  have hs := (qsum hd hw hv k).norm
  have H := (hs.mul_right (L k^d)).tsum_le_tsum (qbound hd hw hv k)
    ((sumK k).summable.mul_left (scaleK d a b))
  rw [hs.tsum_mul_right,(sumK k).summable.tsum_mul_left,(sumK k).tsum_eq] at H
  apply le_trans _ H
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Lpos _).le _)
  unfold quad project
  split_ifs
  · exact norm_tsum_le_tsum_norm hs
  · rw [norm_zero]; exact tsum_nonneg fun _ => norm_nonneg _
end XL.NS
end

/- RegNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

abbrev Curve (B : Type) := B → ℝ → Field
def Reg {B : Type} [MetricSpace B] (x : B) (R T : ℝ) (d : ℕ) (u : Curve B) :=
  Joint x R T u ∧ ∃ a : ℝ, ∀ y, dist y x ≤ R → ∀ t ∈ Icc 0 T, Dec d a (u y t)
def bil {B : Type} (A : Set Wave) (u v : Curve B) : Curve B :=
  fun y t => quad A (u y t) (v y t)
def visc {B : Type} (ν : ℝ) (u : Curve B) : Curve B := fun y t p =>
  ((ν*energy p : ℝ):ℂ)*u y t p
def modeF {B : Type} (n : ℤ) (k : Wave) : Curve B :=
  fun _ _ p => if p = k then ((n:ℂ)/2) else 0
variable {B : Type} [MetricSpace B] {A : Set Wave} {x : B} {R T ν : ℝ}
  {d : ℕ} {u v u' v' : Curve B}
theorem Reg.lower (h : Reg x R T d u) {e : ℕ} (he : e ≤ d) : Reg x R T e u := by
  obtain ⟨j,a,h⟩ := h
  exact ⟨j,a,fun y hy t ht => (h y hy t ht).lower he⟩
theorem Reg.bil (A : Set Wave) (hd : 2 ≤ d) (hu : Reg x R T (d+1) u)
    (hv : Reg x R T (d+1) v) : Reg x R T d (bil A u v) := by
  obtain ⟨ju,a,ha⟩ := hu
  obtain ⟨jv,b,hb⟩ := hv
  refine ⟨?_,scaleK d a b*massK,fun y hy t ht => qdec A hd (ha y hy t ht) (hb y hy t ht)⟩
  intro k
  by_cases hk : k ∈ A
  · simp only [NS.bil,quad,project,hk,ite_true]
    refine continuousOn_tsum (s := region x R T)
      (f := fun p (z : B × ℝ) => qterm (u z.1 z.2) (v z.1 z.2) k p) ?_
      ((sumK k).summable.mul_left (scaleK d a b)) ?_
    · intro p
      exact continuousOn_const.mul ((ju p).mul (jv (k-p)))
    · intro p z hz
      exact qplain hd (ha _ hz.1 _ hz.2) (hb _ hz.1 _ hz.2) _ _
  simp only [NS.bil,quad,project,hk,ite_false]
  exact continuousOn_const
theorem Reg.visc (ν : ℝ) (hu : Reg x R T (d+1) u) : Reg x R T d (visc ν u) := by
  obtain ⟨ju,a,ha⟩ := hu
  refine ⟨fun p => continuousOn_const.mul (ju p),|ν| *a,?_⟩
  intro y hy t ht p
  have hp := Lpos p
  rw [NS.visc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (energyBound p) (abs_nonneg _)) (norm_nonneg _)) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by rw [pow_succ]; ring))
    (mul_le_mul_of_nonneg_left (ha y hy t ht p) (abs_nonneg _))
theorem regF (x : B) (R T : ℝ) (d : ℕ) (n : ℤ) (k : Wave) :
    Reg x R T d (modeF n k) := by
  have := Lpos k
  refine ⟨fun _ => continuousOn_const,‖(n:ℂ)/2‖ * L k^d,?_⟩
  intro y _ t _ p
  by_cases h : p = k
  · simp [modeF,h]
  simp [modeF,h]; positivity
theorem Reg.add (hu : Reg x R T d u) (hv : Reg x R T d v) : Reg x R T d (u+v) := by
  obtain ⟨ju,a,ha⟩ := hu
  obtain ⟨jv,b,hb⟩ := hv
  refine ⟨fun k => (ju k).add (jv k),a+b,?_⟩
  intro y hy t ht p
  have := Lpos p
  exact (mul_le_mul_of_nonneg_right (norm_add_le (u y t p) (v y t p)) (by positivity :
    0 ≤ L p^d)).trans (by rw [add_mul]; exact add_le_add (ha y hy t ht p) (hb y hy t ht p))
theorem Reg.sub (hu : Reg x R T d u) (hv : Reg x R T d v) : Reg x R T d (u-v) := by
  obtain ⟨ju,a,ha⟩ := hu
  obtain ⟨jv,b,hb⟩ := hv
  refine ⟨fun k => (ju k).sub (jv k),a+b,?_⟩
  intro y hy t ht p
  have := Lpos p
  exact (mul_le_mul_of_nonneg_right (norm_sub_le (u y t p) (v y t p)) (by positivity :
    0 ≤ L p^d)).trans (by rw [add_mul]; exact add_le_add (ha y hy t ht p) (hb y hy t ht p))

def Der (x : B) (R T : ℝ) (u v : Curve B) := ∀ y, dist y x ≤ R → D T (u y) (v y)
theorem Der.add (h : Der x R T u u') (g : Der x R T v v') : Der x R T (u+v) (u'+v') :=
  fun y hy t ht k => (h y hy t ht k).fun_add (g y hy t ht k)
theorem Der.sub (h : Der x R T u u') (g : Der x R T v v') : Der x R T (u-v) (u'-v') :=
  fun y hy t ht k => (h y hy t ht k).fun_sub (g y hy t ht k)
theorem Der.subF (h : Der x R T u u') (n : ℤ) (k : Wave) :
    Der x R T (u-modeF n k) u' :=
  fun y hy t ht p => (h y hy t ht p).sub_const _
theorem Der.visc (ν : ℝ) (h : Der x R T u u') : Der x R T (visc ν u) (visc ν u') :=
  fun y hy t ht k => (h y hy t ht k).const_mul _
theorem Der.bil (A : Set Wave) (hd : 2 ≤ d) (h : Der x R T u u') (g : Der x R T v v')
    (hu : Reg x R T (d+1) u) (hv : Reg x R T (d+1) v)
    (hu' : Reg x R T (d+1) u') (hv' : Reg x R T (d+1) v') :
    Der x R T (bil A u v) (bil A u' v + bil A u v') := by
  obtain ⟨a,ha⟩ := hu.2
  obtain ⟨b,hb⟩ := hv.2
  obtain ⟨c,hc⟩ := hu'.2
  obtain ⟨e,he⟩ := hv'.2
  intro y hy t ht k
  by_cases hk : k ∈ A
  · simp only [NS.bil,quad,project,hk,ite_true,Pi.add_apply]
    rw [← (qsum hd (hc y hy t ht) (hb y hy t ht) k).tsum_add
      (qsum hd (ha y hy t ht) (he y hy t ht) k)]
    refine complexSumDiff (f := fun t => qterm (u y t) (v y t) k)
      (d := fun t p => qterm (u' y t) (v y t) k p + qterm (u y t) (v' y t) k p)
      (((sumK k).summable.mul_left (scaleK d c b)).add ((sumK k).summable.mul_left (scaleK d a e)))
      (fun s hs => qsum hd (ha y hy s hs) (hb y hy s hs) k) ?_ ?_ ht
    · intro p s hs
      have H := ((h y hy s hs p).fun_mul (g y hy s hs (k-p))).const_mul (kernel p (k-p) : ℂ)
      rw [mul_add] at H
      exact H
    · intro p s hs
      exact (norm_add_le _ _).trans (add_le_add (qplain hd (hc y hy s hs) (hb y hy s hs) k p)
        (qplain hd (ha y hy s hs) (he y hy s hs) k p))
  simp only [NS.bil,quad,project,hk,ite_false,Pi.add_apply,add_zero]
  exact hasDerivWithinAt_const _ _ _
end XL.NS
end

/- ClassicalNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

structure Flow {B : Type} [MetricSpace B] (w : Curve B) (A : Set Wave) (n : ℤ)
    (ν T R : ℝ) (x : B) : Prop where
  time : 0 < T
  radius : 0 < R
  joint : Joint x R T w
  real : ∀ y, dist y x ≤ R → ∀ t ∈ Icc 0 T, RealField (w y t)
  mean : ∀ y, dist y x ≤ R → ∀ t ∈ Icc 0 T, w y t 0 = 0
  supp : ∀ y, dist y x ≤ R → ∀ t ∈ Icc 0 T, Supported A (w y t)
  ode : ∀ y, dist y x ≤ R → D T (w y) (fun t => rhs A n ν (w y t))

variable {B : Type} [MetricSpace B] {A : Set Wave} {x : B} {R T ν : ℝ}
  {n K : ℤ} {m : ℕ} {w : Curve B}
def drift (A : Set Wave) (n : ℤ) (ν : ℝ) (w : Curve B) : Curve B :=
  bil A w w - visc ν w - modeF n (force n) - modeF n (-force n)
def accel (A : Set Wave) (ν : ℝ) (w v : Curve B) : Curve B :=
  bil A v w + bil A w v - visc ν v
def third (A : Set Wave) (ν : ℝ) (w v b : Curve B) : Curve B :=
  bil A b w + bil A v v + (bil A v v + bil A w b) - visc ν b
def liftFlow (A : Set Wave) (n : ℤ) (ν : ℝ) (w : Curve B) (y : B) : Modes :=
  let v := drift A n ν w
  let b := accel A ν w v
  ⟨w y,v y,b y,third A ν w v b y⟩

theorem Flow.lift (F : Flow w A n ν T R x) (h : Reg x R T 6 w) :
    ∃ C, Family (liftFlow A n ν w) A n ν T C R x := by
  let v := drift A n ν w
  let b := accel A ν w v
  let c := third A ν w v b
  have dw : Der x R T w v := F.ode
  have hv : Reg x R T 5 v := (((Reg.bil A (d:=5) (by decide) h h).sub
    (h.visc ν)).sub (regF _ _ _ _ _ _)).sub (regF _ _ _ _ _ _)
  have w5 : Reg x R T 5 w := h.lower (by decide)
  have w4 : Reg x R T 4 w := h.lower (by decide)
  have v4 : Reg x R T 4 v := hv.lower (by decide)
  have hb : Reg x R T 4 b := ((Reg.bil A (d:=4) (by decide) hv w5).add
    (Reg.bil A (by decide) w5 hv)).sub (hv.visc ν)
  have hc : Reg x R T 3 c := (((Reg.bil A (d:=3) (by decide) hb w4).add
    (Reg.bil A (by decide) v4 v4)).add ((Reg.bil A (by decide) v4 v4).add
    (Reg.bil A (by decide) w4 hb))).sub (hb.visc ν)
  have dv : Der x R T v b := (((Der.bil A (d:=4) (by decide) dw dw w5 w5 hv hv).sub
    (dw.visc ν)).subF n (force n)).subF n (-force n)
  have db : Der x R T b c := ((Der.bil A (d:=3) (by decide) dv dw v4 w4 hb v4).add
    (Der.bil A (d:=3) (by decide) dw dv w4 v4 v4 hb)).sub (dv.visc ν)
  obtain ⟨c₀,h₀⟩ := (h.lower (e:=3) (by decide)).2
  obtain ⟨c₁,h₁⟩ := (hv.lower (e:=3) (by decide)).2
  obtain ⟨c₂,h₂⟩ := (hb.lower (e:=3) (by decide)).2
  obtain ⟨c₃,h₃⟩ := hc.2
  refine ⟨max (max c₀ c₁) (max c₂ c₃),F.time,F.radius,?_,h.1,hv.1,hb.1,hc.1⟩
  intro y hy
  exact ⟨fun _ _ => rfl,F.real y hy,F.mean y hy,F.supp y hy,dw y hy,dv y hy,db y hy,
    fun t ht p => (h₀ y hy t ht p).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun t ht p => (h₁ y hy t ht p).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun t ht p => (h₂ y hy t ht p).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun t ht p => (h₃ y hy t ht p).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Uniform squared Sobolev bound formulated by finite partial sums to avoid
interpreting the totalized infinite sum of a divergent series as zero. -/
def HBound (m : ℕ) (x : B) (R T : ℝ) (w : Curve B) :=
  ∃ M : ℝ, ∀ y, dist y x ≤ R → ∀ t ∈ Icc 0 T, ∀ s : Finset Wave,
    ∑ p ∈ s, ‖w y t p‖^2 * L p ^ m ≤ M

theorem Flow.sobolev (F : Flow w univ n ν T R x) (hm : 12 ≤ m) (H : HBound m x R T w) :
    ∃ C, Family (liftFlow univ n ν w) univ n ν T C R x := by
  obtain ⟨M,hM⟩ := H
  refine F.lift ⟨F.joint,√M,?_⟩
  intro y hy t ht p
  apply Real.le_sqrt_of_sq_le
  have h := hM y hy t ht {p}
  rw [Finset.sum_singleton] at h
  rw [mul_pow,←pow_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (L1 p) hm) (sq_nonneg _)).trans h

theorem Flow.square [ProperSpace B] (F : Flow w (↑(grid K)) n ν T R x) :
    ∃ C, Family (liftFlow (↑(grid K)) n ν w) (↑(grid K)) n ν T C R x := by
  have hc : IsCompact (region x R T) := (isCompact_closedBall x R).prod isCompact_Icc
  have h (p : Wave) : ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ region x R T, ‖w z.1 z.2 p‖*L p^6 ≤ c := by
    obtain ⟨c,hc'⟩ := (hc.image_of_continuousOn ((F.joint p).norm.mul
      (continuousOn_const (c := L p^6)))).bddAbove
    exact ⟨max c 0,le_max_right _ _,fun z hz =>
      (hc' (show ‖w z.1 z.2 p‖*L p^6 ∈ _ from ⟨z,hz,rfl⟩)).trans (le_max_left _ _)⟩
  choose c hn hc' using h
  refine F.lift ⟨F.joint,∑ p ∈ grid K, c p,?_⟩
  intro y hy t ht p
  by_cases hp : p ∈ grid K
  · exact (hc' p (y,t) ⟨hy,ht⟩).trans (Finset.single_le_sum (fun i _ => hn i) hp)
  rw [F.supp y hy t ht p hp,norm_zero,zero_mul]
  exact Finset.sum_nonneg fun i _ => hn i
end XL.NS
end

/- EndNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

variable {n K : ℤ} {m : ℕ} {ν I T R : ℝ} {A : Set Wave}
def Readings (n : ℤ) (w : Field) :=
  (inject n w,moment inv w,moment unitW w,moment energy w)
def Target {B : Type} (w : Curve B) (y : B) (t : ℝ) : Code.Pair :=
  (moment inv (w y t),moment unitW (w y t))
def Rates {B : Type} [MetricSpace B] (e : ℕ) (A : Set Wave) (n : ℤ) (ν : ℝ) (w : Curve B) (x : B) :=
  Law e n ν (liftFlow A n ν w) x

theorem physicalFiber {B : Type} [MetricSpace B] (A : Set Wave) (n : ℤ) (ν : ℝ)
    (w : Curve B) (x : B) (δ : ℝ) :
    alternatives n (liftFlow A n ν w) x δ =
      {y | Readings n (w y 0) = Readings n (w x 0) ∧ dist y x ≤ δ} ∧
    forecast (liftFlow A n ν w) = Target w := ⟨rfl,rfl⟩

theorem physicalHidden {B : Type} [MetricSpace B] {x : B} {w : Curve B} {C : ℝ}
    (F : Family (liftFlow A n ν w) A n ν T C R x) (y : B) (hy : dist y x ≤ R) :
    let U := hidden n (liftFlow A n ν w y)
    HasDerivWithinAt (fun t => inject n (w y t)) U.1 (Icc 0 T) 0 ∧
    HasDerivWithinAt (fun t => moment energy (w y t)) U.2 (Icc 0 T) 0 :=
  ⟨(F.sol y hy).I _ ⟨le_rfl,F.time.le⟩,((F.sol y hy).valid ge.lite).1 _ ⟨le_rfl,F.time.le⟩⟩

/-- All input trajectory hypotheses concern w and its first-order evolution only. -/
theorem galerkinForecast (hn : 3 ≤ n) (hk : n ≤ K) (hv : 0 < ν)
    {x : Square.Space K n} {w : Curve (Square.Space K n)}
    (hx : (Square.flow K n hn hk ν I hv).report x ∈ interior (range (Square.flow K n hn hk ν I hv).report))
    (F : Flow w (↑(grid K)) n ν T R x)
    (init : ∀ y, dist y x ≤ R → w y 0 = finite K n I y) :
    Rates 1 (↑(grid K)) n ν w x := by
  obtain ⟨_,H⟩ := F.square
  exact galerkin hn hk hv hx H init

theorem fullForecast (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν)
    {x : PDE.Space n} {w : Curve (PDE.Space n)}
    (hx : (PDE.flow n hn m ν I hv).report x ∈ interior (range (PDE.flow n hn m ν I hv).report))
    (F : Flow w univ n ν T R x) (hb : HBound m x R T w)
    (init : ∀ y, dist y x ≤ R → w y 0 = smooth n m I y) :
    Rates 1 univ n ν w x := by
  obtain ⟨_,H⟩ := F.sobolev hm hb
  exact navierStokes hn hm hv hx H init

theorem sharpGalerkinForecast (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K) (ν : ℝ) (hv : 0 < ν) :
    let M := Square.flow K n hn hk ν 0 hv
    ∃ x : Square.Space K n, M.report x ∈ interior (range M.report) ∧ Shear x ∧
      ∀ (T R : ℝ) (w : Curve (Square.Space K n)), Flow w (↑(grid K)) n ν T R x →
      (∀ y, dist y x ≤ R → w y 0 = finite K n 0 y) → Rates 2 (↑(grid K)) n ν w x := by
  obtain ⟨x,hi,hs,h⟩ := sharpFinite K n hn hk ν hv
  refine ⟨x,hi,hs,?_⟩
  intro T R w F h0
  obtain ⟨C,H⟩ := F.square
  exact h T C R _ H h0

theorem sharpFullForecast (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m) (ν : ℝ) (hv : 0 < ν) :
    let M := PDE.flow n hn m ν 0 hv
    ∃ z : Z sizes, z 3 = 0 ∧ M.report (center n z) ∈ interior (range M.report) ∧
      ∀ (T R : ℝ) (w : Curve (PDE.Space n)), Flow w univ n ν T R (center n z) →
      HBound m (center n z) R T w →
      (∀ y, dist y (center n z) ≤ R → w y 0 = smooth n m 0 y) →
        Rates 2 univ n ν w (center n z) := by
  obtain ⟨z,hz,hi,h⟩ := sharpFull n hn m hm ν hv
  refine ⟨z,hz,hi,?_⟩
  intro T R w F hb h0
  obtain ⟨C,H⟩ := F.sobolev hm hb
  exact h T C R _ H h0
end XL.NS
end

/- RealityNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

variable {n K : ℤ}
theorem gridNeg (K : ℤ) (p : Wave) : -p ∈ grid K ↔ p ∈ grid K := by
  obtain ⟨a,b⟩ := p
  simp [grid,Prod.ext_iff]
  omega
theorem finiteSupp (hn : 3 ≤ n) (hk : n ≤ K) (I : ℝ) (x : Square.Space K n) :
    Supported (↑(grid K)) (finite K n I x) := by
  intro p h
  have H := miss x.1 x.2.1 x.2.2.1 p (K:=K) (n:=n) (fun e => h (fits hn hk e))
  simpa only [picked,finite,field,padded hn hk I _ p h,zero_add] using H
theorem rowReal {t l : ℤ} (ht : 0 < t) (hl : 0 < l) {d : ℕ} (a b : CMap d) (x : E d) :
    RealField (fun p => row t l p a b x) := by
  rintro ⟨i,j⟩
  simp only [row,Prod.neg_mk,Prod.mk.injEq]
  split_ifs <;> first | omega | simp [reflect]
theorem zReal (hK : 3 ≤ K) (i : J) (z : E (dims i)) :
    RealField (fun p => Zmap K i p z) := by
  intro p
  change Zmap K i (-p) z = conj (Zmap K i p z)
  have e : line i K (-p) ↔ line i K p := by
    have h (x t : ℤ) : (-x = t ∨ -x = -t) ↔ (x = t ∨ x = -t) := by omega
    simp only [line,Prod.fst_neg,Prod.snd_neg,h,neg_eq_zero]
  by_cases h : line i K p
  · have h' := e.mpr h
    simp only [Zmap,dite_eq_left h,dite_eq_left h',LinearMap.smul_apply,Complex.real_smul,
      map_mul,Complex.conj_ofReal]
    by_cases v : i = 0 ∨ i = 1
    · simp only [ite_eq_left v,Prod.snd_neg]
      unfold line at h
      split_ifs <;> first | omega | simp [reflect]
    have H := rowReal (t:=if i = 2 then K-1 else K) (l:=K) (by split_ifs <;> omega) (by omega) (pair (dims i) 0) (pair _ 2) z p
    simp only [ite_eq_right v,H]
  rw [Zsupp K i p h,Zsupp K i _ (mt e.mp h)]; simp
theorem finiteReal (hn : 3 ≤ n) (hk : n ≤ K) (I : ℝ) (x : Square.Space K n) :
    RealField (finite K n I x) := by
  intro p
  by_cases hp : p = 0
  · subst p
    have e := finiteSupp hn hk I x 0 (by exact Finset.notMem_erase _ _)
    simp [e]
  have e : Square.upper (-p) ↔ ¬ Square.upper p := by
    obtain ⟨a,b⟩ := p
    simp [Square.upper,Prod.ext_iff] at hp ⊢; omega
  have hb : background K n I x.2.2.2 (-p) = conj (background K n I x.2.2.2 p) := by
    by_cases h : Square.upper p <;> simp [background,e,h]
  have hz (i : J) : Zmap K i (-p) (x.2.2.1 i) = conj (Zmap K i p (x.2.2.1 i)) :=
    zReal (hn.trans hk) i _ p
  have hr := rowReal (t:=1) (l:=1) (by decide) (by decide) (pair 4 0) (pair 4 2) x.1 p
  have hy := rowReal (t:=n-1) (l:=1) (by omega) (by decide)
    (-(reflect (pair 4 2))) (reflect (pair 4 0)) x.2.1 p
  simp only [finite,field,hb,hz,Xmap,Ymap,LinearMap.smul_apply,hr,hy,Complex.real_smul,
    map_add,map_mul,Complex.conj_ofReal,map_sum]
theorem finiteCont (K n : ℤ) (I : ℝ) (p : Wave) :
    Continuous (fun x : Square.Space K n => finite K n I x p) := by
  have hb : Continuous (fun x : Square.Space K n => background K n I x.2.2.2 p) := by
    unfold background upperCoeff
    split_ifs <;> fun_prop
  have hx := (Xmap p).continuous_of_finiteDimensional
  have hy := (Ymap n p).continuous_of_finiteDimensional
  have hz (i : J) := (Zmap K i p).continuous_of_finiteDimensional
  unfold finite field
  fun_prop
end XL.NS
end

/- GridNS -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

variable {n K : ℤ} {ν : ℝ}
abbrev Grid (K : ℤ) := (↥(grid K)) → ℂ
def samples (K : ℤ) (w : Field) : Grid K := fun p => w p
def pad (K : ℤ) (f : Grid K) : Field := fun p => if h : p ∈ grid K then f ⟨p,h⟩ else 0
def restore (K : ℤ) (f : Grid K) : Field := fun p =>
  (pad K f p + conj (pad K f (-p)))/2
theorem restoreReal (K : ℤ) (f : Grid K) : RealField (restore K f) := by
  intro p; simp [restore,add_comm,map_ofNat]
theorem restoreSupp (K : ℤ) (f : Grid K) : Supported (↑(grid K)) (restore K f) := by
  intro p hp
  change p ∉ grid K at hp
  simp [restore,pad,gridNeg,hp]
theorem restoreId {w : Field} (hr : RealField w) (hs : Supported (↑(grid K)) w) :
    restore K (samples K w) = w := by
  have ep : pad K (samples K w) = w := by
    funext p
    by_cases h : p ∈ grid K
    · simp [pad,samples,h]
    simp [pad,h,hs _ h]
  funext p
  rw [restore,ep,hr]
  simp
theorem realAdv {w : Field} (hr : RealField w) : RealField (adv w) := by
  intro p
  unfold adv
  rw [← (Equiv.neg Wave).tsum_eq (term w (-p)),Complex.conj_tsum]
  apply tsum_congr
  intro q
  change term w (-p) (-q) = _
  have e : kernel (-q) (-(p-q)) = kernel q (p-q) := by
    rw [kernel,kernel,eneg]
    congr 1; simp [det]; ring
  simp only [term,show -p - -q = -(p-q) by abel,e,hr q,hr (p-q),map_mul,Complex.conj_ofReal]
theorem realRhs {w : Field} (hr : RealField w) (K n : ℤ) (ν : ℝ) :
    RealField (rhs (↑(grid K)) n ν w) := by
  intro p
  have q : project (↑(grid K)) (adv w) (-p) = conj (project (↑(grid K)) (adv w) p) := by
    by_cases h : p ∈ grid K <;> simp only [project,Finset.mem_coe,gridNeg,h,ite_false,ite_true,
      realAdv hr p,map_zero]
  have h : (-p = force n) ↔ p = -force n := neg_eq_iff_eq_neg
  simp only [rhs,q,hr p,eneg,h,neg_inj,map_sub,map_mul,Complex.conj_ofReal]
  split_ifs <;> simp [map_ofNat]
theorem suppRhs (hn : 3 ≤ n) (hk : n ≤ K) {w : Field} (hs : Supported (↑(grid K)) w)
    (ν : ℝ) : Supported (↑(grid K)) (rhs (↑(grid K)) n ν w) := by
  intro p hp
  have hf : force n ∈ grid K := by simp [force,grid]; omega
  have e : p ≠ force n := fun h => hp (h.symm ▸ hf)
  have f : p ≠ -force n := fun h => hp (h.symm ▸ (gridNeg K _).mpr hf)
  simp only [rhs,project,ite_eq_right hp,ite_eq_right e,ite_eq_right f,hs p hp,mul_zero,sub_zero]

def vf (K n : ℤ) (ν : ℝ) (f : Grid K) := samples K (rhs (↑(grid K)) n ν (restore K f))
theorem cdRestore (K : ℤ) (p : Wave) : ContDiff ℝ 1 (fun f => restore K f p) := by
  have h (q : Wave) : ContDiff ℝ 1 (fun f => pad K f q) := by
    unfold pad
    split_ifs <;> fun_prop
  have hh : ContDiff ℝ 1 (fun f => conj (pad K f (-p))) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (h (-p))
  unfold restore
  fun_prop
theorem cdVf (K n : ℤ) (ν : ℝ) : ContDiff ℝ 1 (vf K n ν) := by
  apply contDiff_pi.mpr
  intro p
  have e (f : Grid K) : adv (restore K f) p.val =
      ∑ q ∈ grid K, term (restore K f) p.val q :=
    tsum_eq_sum (fun q h => by simp [term,restoreSupp K f q h])
  have hs : ContDiff ℝ 1 (fun f => adv (restore K f) p.val) := by
    simp_rw [e]
    apply ContDiff.sum
    intro q _
    exact contDiff_const.mul ((cdRestore K q).mul (cdRestore K _))
  have hk : p.val ∈ (↑(grid K) : Set Wave) := p.property
  have he := cdRestore K p.val
  simp only [vf,samples,rhs,project,ite_eq_left hk]
  exact ((hs.sub (contDiff_const.mul he)).sub contDiff_const).sub contDiff_const
end XL.NS
end

/- FastODE -/
noncomputable section
namespace XL.NS
open Square PDE Real Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 300000

variable {n K : ℤ} {ν I : ℝ}
theorem restoredDeriv {f : ℝ → Grid K} {z : Grid K} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f z s t) (p : Wave) :
    HasDerivWithinAt (fun a => restore K (f a) p) (restore K z p) s t := by
  have hp (q : Wave) : HasDerivWithinAt (fun a => pad K (f a) q) (pad K z q) s t := by
    by_cases hq : q ∈ grid K
    · simp only [pad,dite_eq_left hq]; exact hasDerivWithinAt_pi.mp h ⟨q,hq⟩
    simp only [pad,dite_eq_right hq]; exact hasDerivWithinAt_const _ _ _
  exact ((hp p).fun_add (hp (-p)).star).div_const 2

theorem localParam {P E : Type} [MetricSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : ContDiff ℝ 1 V) {g : P → E} (cg : Continuous g) (x : P) :
    ∃ (T R : ℝ) (α : P → ℝ → E), 0 < T ∧ 0 < R ∧
      ContinuousOn (fun a : P × ℝ => α a.1 a.2) (region x R T) ∧
      ∀ y, dist y x ≤ R → α y 0 = g y ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (α y) (V (α y t)) (Icc 0 T) t := by
  obtain ⟨T,hT,a,r,L,b,hr,H⟩ :=
    IsPicardLindelof.of_contDiffAt_one (hV.contDiffAt (x := g x))
  obtain ⟨f,hf,cf⟩ := (H 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hpos : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (cg.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds (g x) hpos))
  have hs : Icc (0:ℝ) T ⊆ Icc (0-T) (0+T) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨T,R,fun y t => f (g y,t),hT,hR,?_,?_⟩
  · have Hmap : Continuous (fun a : P × ℝ => (g a.1,a.2)) := (cg.comp continuous_fst).prodMk continuous_snd
    have Hsub : MapsTo (fun a : P × ℝ => (g a.1,a.2)) (region x R T) (Metric.closedBall (g x) r ×ˢ Icc (0-T) (0+T)) := fun _ h => ⟨sub h.1, hs h.2⟩
    exact ContinuousOn.comp cf Hmap.continuousOn Hsub
  intro y hy
  have h := hf (g y) (sub (Metric.mem_closedBall.mpr hy))
  exact ⟨h.1,fun t ht => (h.2 t (hs ht)).mono hs⟩

theorem localSquare (hn : 3 ≤ n) (hk : n ≤ K) (ν I : ℝ) (x : Square.Space K n) :
    ∃ (T R : ℝ) (w : Curve (Square.Space K n)), Flow w (↑(grid K)) n ν T R x ∧
      ∀ y, dist y x ≤ R → w y 0 = finite K n I y := by
  let g := fun y => samples K (finite K n I y)
  have cg : Continuous g := continuous_pi fun p => finiteCont K n I p.val
  obtain ⟨T,R,f,hT,hR,hco,hf⟩ := localParam (cdVf K n ν) cg x
  let w := fun y t => restore K (f y t)
  have hinit (y : Square.Space K n) (hy : dist y x ≤ R) : w y 0 = finite K n I y := by
    unfold w
    rw [(hf y hy).1]
    exact restoreId (finiteReal hn hk I y) (finiteSupp hn hk I y)
  refine ⟨T,R,w,⟨hT,hR,?_,fun _ _ _ _ => restoreReal _ _,
    fun _ _ _ _ => restoreSupp _ _ 0 (Finset.notMem_erase _ _),
    fun _ _ _ _ => restoreSupp _ _,?_⟩,hinit⟩
  · intro p
    exact (cdRestore K p).continuous.comp_continuousOn hco
  · intro y hy t ht p
    have hd := restoredDeriv ((hf y hy).2 t ht) p
    change HasDerivWithinAt (fun a => w y a p)
      (restore K (samples K (rhs (↑(grid K)) n ν (w y t))) p) (Icc 0 T) t at hd
    rw [restoreId (realRhs (restoreReal K _) K n ν) (suppRhs hn hk (restoreSupp K _) ν)] at hd
    exact hd

/-- Local existence and coding in one statement, without input solution hypotheses. -/
theorem existsGalerkinForecast (hn : 3 ≤ n) (hk : n ≤ K) (hv : 0 < ν)
    (x : Square.Space K n)
    (hx : (Square.flow K n hn hk ν I hv).report x ∈ interior (range (Square.flow K n hn hk ν I hv).report)) :
    ∃ (T R : ℝ) (w : Curve (Square.Space K n)), Flow w (↑(grid K)) n ν T R x ∧
      (∀ y, dist y x ≤ R → w y 0 = finite K n I y) ∧ Rates 1 (↑(grid K)) n ν w x := by
  obtain ⟨T,R,w,F,h⟩ := localSquare hn hk ν I x
  exact ⟨T,R,w,F,h,galerkinForecast hn hk hv hx F h⟩

theorem existsSharpGalerkin (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K) (ν : ℝ) (hv : 0 < ν) :
    let M := Square.flow K n hn hk ν 0 hv
    ∃ x : Square.Space K n, M.report x ∈ interior (range M.report) ∧ Shear x ∧
      ∃ (T R : ℝ) (w : Curve (Square.Space K n)), Flow w (↑(grid K)) n ν T R x ∧
      (∀ y, dist y x ≤ R → w y 0 = finite K n 0 y) ∧ Rates 2 (↑(grid K)) n ν w x := by
  obtain ⟨x,hi,hx,h⟩ := sharpGalerkinForecast K n hn hk ν hv
  obtain ⟨T,R,w,F,h0⟩ := localSquare hn hk ν 0 x
  exact ⟨x,hi,hx,T,R,w,F,h0,h T R w F h0⟩
end XL.NS
end

/- Certificate -/
noncomputable section
namespace XL.NS
open Square PDE Real Set MeasureTheory
set_option maxHeartbeats 600000
variable {B : Type} [MetricSpace B] {A : Set Wave} {x : B}
  {w : Curve B} {n K : ℤ} {ν I T R C : ℝ} {e m : ℕ}

def timePair (n : ℤ) (T : ℝ) (w : Curve B) (y : B) : Code.Pair :=
  (derivWithin (fun t => inject n (w y t)) (Icc 0 T) 0,
   derivWithin (fun t => moment energy (w y t)) (Icc 0 T) 0)

def actual (e : ℕ) (n : ℤ) (T R : ℝ) (w : Curve B) (x : B) :=
  ∃ c l L ρ : ℝ, 0 < c ∧ 0 < l ∧ 0 < L ∧ 0 < ρ ∧ ρ ≤ R ∧ 2*ρ ≤ T ∧
  ∀ δ h : ℝ, 0 < δ → δ ≤ ρ → 0 < h → h ≤ ρ →
   let S := {y | Readings n (w y 0) = Readings n (w x 0) ∧ dist y x ≤ δ}
   ENNReal.ofReal (c*δ^4) ≤ volume (timePair n T w '' S) ∧
   (∀ {ι : Type} [Fintype ι] (D : ι → Code.Path), Code.Reliable S (Target w) h D →
     l * (1+δ^2/h)^2 ≤ (Fintype.card ι : ℝ)) ∧
   ∃ k : ℕ, (k:ℝ) ≤ L*(1+δ^e/h)^2 ∧
     ∃ D : Fin k → Code.Path, Code.Reliable S (Target w) h D

theorem certificate (hv : 0 < ν) (F : Family (liftFlow A n ν w) A n ν T C R x)
    (rate : Rates e A n ν w x) : actual e n T R w x := by
  obtain ⟨c,L,b,hc,hL,hb,H⟩ := rate
  let a := (n:ℝ)^2
  let v := 2*ν
  let D := 8*L*(1+|a|+|v|)
  have hp : 0 < D := by unfold D; positivity
  have hg : 0 < Code.gain a v := by unfold Code.gain v; positivity
  let ρ := min b (min R (T/2))
  have hr : ρ ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have ht : ρ ≤ T/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,min 1 (c/(2*Code.gain a v)^2)/4,(2+D)^2,ρ,hc,by positivity,by positivity,
    lt_min hb (lt_min F.radius (half_pos F.time)),hr,by linarith,?_⟩
  intro δ h hδ hd hh hs
  obtain ⟨area,lo,k,hk,Hk⟩ := H δ h hδ (hd.trans (min_le_left _ _)) hh (hs.trans (min_le_left _ _))
  refine ⟨?_,lo,k,?_,Hk⟩
  · have eq : imageU n (liftFlow A n ν w) x δ = timePair n T w ''
        {y | Readings n (w y 0) = Readings n (w x 0) ∧ dist y x ≤ δ} := by
      unfold imageU
      rw [(physicalFiber A n ν w x δ).1]
      apply Set.image_congr
      intro y hy
      have hy' := physicalHidden F y (hy.2.trans (hd.trans hr))
      have hu := uniqueDiffOn_Icc F.time 0 (left_mem_Icc.mpr F.time.le)
      exact Prod.ext (hy'.1.derivWithin hu).symm (hy'.2.derivWithin hu).symm
    rw [←eq]; exact area
  · refine hk.trans ?_
    change (2+2*(L*δ^e)/Code.step a v h)^2 ≤ _
    rw [←mul_pow]
    have he : 2*(L*δ^e)/Code.step a v h = D*(δ^e/h) := by
      unfold Code.step D
      have hz : 0 < 1+|a|+|v| := by positivity
      field_simp; ring
    rw [he]
    exact pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ δ^e/h by positivity]) _

theorem actualGalerkin (hn : 3 ≤ n) (hk : n ≤ K) (hv : 0 < ν)
    (x : Square.Space K n)
    (hx : (Square.flow K n hn hk ν I hv).report x ∈ interior (range (Square.flow K n hn hk ν I hv).report)) :
    ∃ (T R : ℝ) (w : Curve (Square.Space K n)), Flow w (↑(grid K)) n ν T R x ∧
      (∀ y, dist y x ≤ R → w y 0 = finite K n I y) ∧ actual 1 n T R w x := by
  obtain ⟨T,R,w,F,h0,H⟩ := existsGalerkinForecast hn hk hv x hx
  obtain ⟨_,h⟩ := F.square
  exact ⟨T,R,w,F,h0,certificate hv h H⟩

theorem actualSharpGalerkin (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K) (ν : ℝ) (hv : 0 < ν) :
    let M := Square.flow K n hn hk ν 0 hv
    ∃ x : Square.Space K n, M.report x ∈ interior (range M.report) ∧ Shear x ∧
      ∃ (T R : ℝ) (w : Curve (Square.Space K n)), Flow w (↑(grid K)) n ν T R x ∧
      (∀ y, dist y x ≤ R → w y 0 = finite K n 0 y) ∧ actual 2 n T R w x := by
  obtain ⟨x,hi,hx,T,R,w,F,h0,H⟩ := existsSharpGalerkin K n hn hk ν hv
  obtain ⟨_,h⟩ := F.square
  exact ⟨x,hi,hx,T,R,w,F,h0,certificate hv h H⟩

theorem actualFull (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν)
    {x : PDE.Space n} {w : Curve (PDE.Space n)}
    (hx : (PDE.flow n hn m ν I hv).report x ∈ interior (range (PDE.flow n hn m ν I hv).report))
    (F : Flow w univ n ν T R x) (hb : HBound m x R T w)
    (init : ∀ y, dist y x ≤ R → w y 0 = smooth n m I y) :
    actual 1 n T R w x := by
  obtain ⟨_,h⟩ := F.sobolev hm hb
  exact certificate hv h (fullForecast hn hm hv hx F hb init)

theorem actualSharpFull (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m) (ν : ℝ) (hv : 0 < ν) :
    let M := PDE.flow n hn m ν 0 hv
    ∃ z : Z sizes, z 3 = 0 ∧ M.report (center n z) ∈ interior (range M.report) ∧
      ∀ (T R : ℝ) (w : Curve (PDE.Space n)), Flow w univ n ν T R (center n z) →
      HBound m (center n z) R T w →
      (∀ y, dist y (center n z) ≤ R → w y 0 = smooth n m 0 y) →
        actual 2 n T R w (center n z) := by
  obtain ⟨z,hz,hi,H⟩ := sharpFullForecast n hn m hm ν hv
  refine ⟨z,hz,hi,?_⟩
  intro T R w F hb init
  obtain ⟨_,h⟩ := F.sobolev hm hb
  exact certificate hv h (H T R w F hb init)
end XL.NS
end

/- Kernel dependency report -/

-- Source module XLSobolev
/-! # Local existence and forecast ambiguity in two-dimensional Kolmogorov flow
See the accompanying audit for the precise scope and conventions. -/

/- SizeP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

def S (p : Wave) := √(L p)
def W (m : ℕ) (p : Wave) := S p ^ m
theorem s1 (p : Wave) : 1 ≤ S p := Real.one_le_sqrt.mpr (L1 p)
theorem sp (p : Wave) : 0 < S p := zero_lt_one.trans_le (s1 p)
theorem s2 (p : Wave) : S p ^ 2 = L p := Real.sq_sqrt (Lpos p).le
theorem w2 (m : ℕ) (p : Wave) : W m p ^ 2 = L p ^ m := by
  rw [W,←pow_mul,mul_comm, pow_mul,s2]
theorem w1 (m : ℕ) (p : Wave) : 1 ≤ W m p := one_le_pow₀ (s1 p)
theorem wp (m : ℕ) (p : Wave) : 0 < W m p := zero_lt_one.trans_le (w1 m p)
theorem wle {m j : ℕ} (hm : 2*j ≤ m) (p : Wave) : L p^j ≤ W m p := by
  rw [W,←s2,←pow_mul]
  exact pow_le_pow_right₀ (s1 p) hm
theorem wAdd (m : ℕ) (p q : Wave) : W m (p+q) ≤ 2^m * (W m p + W m q) := by
  have H : S (p+q) ≤ 2 * max (S p) (S q) := by
    have := lAdd p q
    have hp := sp p
    have hq := sp q
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow,show (2:ℝ)^2=4 by norm_num]
    apply this.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le (by rw [←s2]; gcongr; exact le_max_left _ _)
      (by rw [←s2]; gcongr; exact le_max_right _ _)
  refine (pow_le_pow_left₀ (sp _).le H m).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (S p) (S q) with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (wp _ _).le
  rw [max_eq_left h]; exact le_add_of_nonneg_right (wp _ _).le
structure Size (g : Test) (a : ℝ) : Prop where
  pos : 0 ≤ a
  nn : ∀ p, 0 ≤ g p
  partials : ∀ s : Finset Wave, ∑ p ∈ s, g p ^ 2 ≤ a ^ 2

variable {g h : Test} {a b : ℝ}
theorem Size.le (ha : Size g a) (p : Wave) : g p ≤ a := by
  have h := ha.partials {p}
  rw [Finset.sum_singleton] at h
  nlinarith [ha.pos]
theorem Size.mono (ha : Size g a) (hab : a ≤ b) : Size g b :=
  ⟨ha.pos.trans hab,ha.nn,fun s => (ha.partials s).trans (pow_le_pow_left₀ ha.pos hab _)⟩
theorem Size.dom (ha : Size g a) (hn : ∀ p, 0 ≤ h p) (he : ∀ p, h p ≤ g p) : Size h a :=
  ⟨ha.pos,hn,fun s => (Finset.sum_le_sum (fun p _ => pow_le_pow_left₀ (hn p) (he p) _)).trans (ha.partials s)⟩
theorem Size.scale (ha : Size g a) (hb : 0 ≤ b) : Size (fun p => b*g p) (b*a) := by
  refine ⟨mul_nonneg hb ha.pos,fun p => mul_nonneg hb (ha.nn p),?_⟩
  intro s
  simp only [mul_pow,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ha.partials s) (sq_nonneg _)
theorem Size.add (ha : Size g a) (hb : Size h b) : Size (fun p => g p + h p) (a+b) := by
  refine ⟨add_nonneg ha.pos hb.pos,fun p => add_nonneg (ha.nn p) (hb.nn p),?_⟩
  intro s
  have u := Real.sum_mul_le_sqrt_mul_sqrt s g h
  have v := mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha.pos,ha.partials s⟩)
    (Real.sqrt_le_iff.mpr ⟨hb.pos,hb.partials s⟩) (sqrt_nonneg _) ha.pos
  simp only [add_sq,Finset.sum_add_distrib, mul_assoc,← Finset.mul_sum]
  linarith [ha.partials s,hb.partials s]
def Jw (p : Wave) := 1/L p^2
def mass := ∑' p, Jw p
theorem js : Summable Jw := majorant
theorem jn (p : Wave) : 0 ≤ Jw p := by have := Lpos p; unfold Jw; positivity
theorem mp : 0 < mass := js.tsum_pos jn 0 (by unfold Jw; have := Lpos 0; positivity)
def avg (g : Test) (k : Wave) := ∑' p, Jw p*g (k-p)
theorem Size.avgSum (ha : Size g a) (k : Wave) : Summable (fun p => Jw p*g (k-p)) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (jn _) (ha.nn _))
    (fun _ => mul_le_mul_of_nonneg_left (ha.le _) (jn _)) (js.mul_right a)
theorem Size.avgSq (ha : Size g a) (k : Wave) :
    Summable (fun p => Jw p*g (k-p)^2) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (jn _) (sq_nonneg _))
    (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.nn _) (ha.le _) 2) (jn _))
    (js.mul_right (a^2))
theorem Size.jensen (ha : Size g a) (k : Wave) :
    avg g k ^ 2 ≤ mass * ∑' p, Jw p*g (k-p)^2 := by
  let c := avg g k
  have hr (p : Wave) : Jw p*(2*c)*g (k-p) ≤ Jw p*c^2/mass + Jw p*g (k-p)^2*mass := by
    have H := mul_nonneg (jn p) (sq_nonneg (c-mass*g (k-p)))
    have hh := mp
    field_simp
    linarith
  have H := ((ha.avgSum k).mul_left (2*c)).tsum_le_tsum
    (fun p => show (2*c)*(Jw p*g (k-p)) ≤ Jw p*(c^2/mass) + Jw p*g (k-p)^2*mass by
      convert hr p using 1 <;> ring)
    ((js.mul_right (c^2/mass)).add ((ha.avgSq k).mul_right mass))
  rw [(ha.avgSum k).tsum_mul_left,(js.mul_right _).tsum_add ((ha.avgSq k).mul_right _),
    js.tsum_mul_right,(ha.avgSq k).tsum_mul_right] at H
  change 2*c*c ≤ mass*(c^2/mass) + _ at H
  rw [mul_div_cancel₀ _ mp.ne'] at H
  change c^2 ≤ _
  linarith
theorem Size.young (ha : Size g a) : Size (avg g) (mass*a) := by
  refine ⟨mul_nonneg mp.le ha.pos,fun k => tsum_nonneg fun p => mul_nonneg (jn _) (ha.nn _),?_⟩
  intro s
  refine (Finset.sum_le_sum (fun k (_ : k ∈ s) => ha.jensen k)).trans ?_
  rw [← Finset.mul_sum,← Summable.tsum_finsetSum (fun k (_ : k ∈ s) => ha.avgSq k)]
  have he (p : Wave) : ∑ k ∈ s, Jw p*g (k-p)^2 ≤ Jw p*a^2 := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (jn _)
    have h := ha.partials (s.image (fun k => k-p))
    rw [Finset.sum_image (by intro i _ j _ e; exact sub_left_inj.mp e)] at h
    exact h
  have H := Real.tsum_le_of_sum_le (f:=fun p => ∑ k ∈ s, Jw p*g (k-p)^2)
    (fun p => Finset.sum_nonneg fun _ _ => mul_nonneg (jn p) (sq_nonneg _))
    (fun u => (Finset.sum_le_sum (fun p (_ : p ∈ u) => he p)).trans
      ((js.mul_right _).sum_le_tsum u (fun p _ => mul_nonneg (jn p) (sq_nonneg _))))
  rw [js.tsum_mul_right] at H
  exact (mul_le_mul_of_nonneg_left H mp.le).trans (le_of_eq (by unfold mass; ring))
end XL.NS.PDEFlow
end

/- CapP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {P : Type} {m : ℕ} {a b : ℝ} {u v : Curve P}
def Cap (m : ℕ) (a : ℝ) (u : Curve P) :=
  ∀ y, ∃ g, Size g a ∧ ∀ t p, ‖u y t p‖ * W m p ≤ g p
def Coeff [TopologicalSpace P] (u : Curve P) :=
  ∀ p, Continuous (fun z : P × ℝ => u z.1 z.2 p)
theorem Cap.mono (h : Cap m a u) (hab : a ≤ b) : Cap m b u := by
  intro y
  obtain ⟨g,hg,e⟩ := h y
  exact ⟨g,hg.mono hab,e⟩
theorem Cap.point (h : Cap m a u) (y : P) (t : ℝ) (p : Wave) :
    ‖u y t p‖ * W m p ≤ a := by
  obtain ⟨g,hg,e⟩ := h y
  exact (e t p).trans (hg.le _)
theorem Cap.bound (h : Cap m a u) (y : P) (t : ℝ) (p : Wave) : ‖u y t p‖ ≤ a :=
  (le_mul_of_one_le_right (norm_nonneg _) (w1 m p)).trans (h.point y t p)
theorem Cap.dec (h : Cap m a u) (hm : 12 ≤ m) (y : P) (t : ℝ) : Dec 3 a (u y t) :=
  fun p => (mul_le_mul_of_nonneg_left (wle (by omega : 2*3 ≤ m) p) (norm_nonneg _)).trans (h.point y t p)
theorem Cap.sob (h : Cap m a u) (y : P) (t : ℝ) (s : Finset Wave) :
    ∑ p ∈ s, ‖u y t p‖^2 * L p ^ m ≤ a^2 := by
  obtain ⟨g,hg,e⟩ := h y
  refine le_trans (Finset.sum_le_sum ?_) (hg.partials s)
  intro p _
  rw [←w2,←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (wp _ _).le) (e t p) _
theorem Cap.add (h : Cap m a u) (k : Cap m b v) : Cap m (a+b) (u+v) := by
  intro y
  obtain ⟨g,hg,e⟩ := h y
  obtain ⟨f,hf,d⟩ := k y
  refine ⟨_,hg.add hf,?_⟩
  intro t p
  refine (mul_le_mul_of_nonneg_right (norm_add_le (u y t p) (v y t p)) (wp m p).le).trans ?_
  rw [add_mul]; exact add_le_add (e t p) (d t p)
theorem Cap.zero (m : ℕ) (P : Type) : Cap m 0 (0 : Curve P) :=
  fun _ => ⟨fun _ => 0,⟨le_rfl,fun _ => le_rfl,by simp⟩,by simp⟩
theorem sizeSum {g : ℕ → Test} {a : ℕ → ℝ} (h : ∀ i, Size (g i) (a i)) (s : Finset ℕ) :
    Size (fun p => ∑ i ∈ s, g i p) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih
theorem sizeSeries {g : ℕ → Test} {a : ℕ → ℝ} (h : ∀ i, Size (g i) (a i)) (ha : Summable a) :
    Size (fun p => ∑' i, g i p) (∑' i, a i) := by
  have H (p : Wave) : Summable (fun i => g i p) :=
    Summable.of_nonneg_of_le (fun i => (h i).nn p) (fun i => (h i).le p) ha
  refine ⟨tsum_nonneg (fun i => (h i).pos),fun p => tsum_nonneg fun i => (h i).nn p,?_⟩
  intro s
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum s (fun p _ => ((H p).hasSum.tendsto_sum_nat).pow 2))
    (ha.hasSum.tendsto_sum_nat.pow 2)
    (Eventually.of_forall fun i => (sizeSum h (Finset.range i)).partials s)

def series (u : ℕ → Curve P) : Curve P := fun y t p => ∑' i, u i y t p
theorem capSeries {u : ℕ → Curve P} {a : ℕ → ℝ} (h : ∀ i, Cap m (a i) (u i)) (ha : Summable a) :
    Cap m (∑' i, a i) (series u) := by
  intro y
  choose g hg H using fun i => h i y
  refine ⟨_,sizeSeries hg ha,?_⟩
  intro t p
  have h1 : Summable (fun i => ‖u i y t p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (h i).bound y t p) ha
  have h2 : Summable (fun i => g i p) := Summable.of_nonneg_of_le
    (fun i => (hg i).nn p) (fun i => (hg i).le p) ha
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm h1) (wp m p).le).trans ?_
  rw [←h1.tsum_mul_right]
  exact (h1.mul_right _).tsum_le_tsum (fun i => H i t p) h2

theorem coeffSeries [TopologicalSpace P] {u : ℕ → Curve P} {a : ℕ → ℝ}
    (h : ∀ i, Cap m (a i) (u i)) (ha : Summable a) (hc : ∀ i, Coeff (u i)) :
    Coeff (series u) := fun p => continuous_tsum (fun i => hc i p) ha
      (fun i z => (h i).bound z.1 z.2 p)
end XL.NS.PDEFlow
end

/- LossP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {P : Type} {m : ℕ} {a b : ℝ} {u v : Curve P}
def Load (m : ℕ) (a : ℝ) (u : Curve P) :=
  ∀ y, ∃ g, Size g a ∧ ∀ t p, ‖u y t p‖ * W m p ≤ S p * g p
theorem Cap.load (h : Cap m a u) : Load m a u := by
  intro y
  obtain ⟨g,hg,e⟩ := h y
  exact ⟨g,hg,fun t p => (e t p).trans (le_mul_of_one_le_left (hg.nn _) (s1 _))⟩
theorem Load.add (h : Load m a u) (k : Load m b v) : Load m (a+b) (u+v) := by
  intro y
  obtain ⟨g,hg,e⟩ := h y
  obtain ⟨f,hf,d⟩ := k y
  refine ⟨_,hg.add hf,?_⟩
  intro t p
  refine (mul_le_mul_of_nonneg_right (norm_add_le (u y t p) (v y t p)) (wp m p).le).trans ?_
  rw [add_mul,mul_add]; exact add_le_add (e t p) (d t p)
theorem kernelSharp (p k : Wave) : |kernel p (k-p)| ≤ 2*S k := by
  have h1 (z : Wave) : |(z.1:ℝ)| ≤ S z := by
    have := s2 z
    unfold L energy at this
    nlinarith [sp z,sq_abs (z.1:ℝ),sq_nonneg (z.2:ℝ)]
  have h2 (z : Wave) : |(z.2:ℝ)| ≤ S z := by
    have := s2 z
    unfold L energy at this
    nlinarith [sp z,sq_abs (z.2:ℝ),sq_nonneg (z.1:ℝ)]
  by_cases e : p = 0
  · subst p; simp [kernel,det]; have := sp k; positivity
  have he := energyOne e
  have h3 : |(p.1:ℝ)| ≤ energy p := by
    have h : (p.1:ℝ)^2 ≤ energy p := by unfold energy; nlinarith
    nlinarith [sq_abs (p.1:ℝ)]
  have h4 : |(p.2:ℝ)| ≤ energy p := by
    have h : (p.2:ℝ)^2 ≤ energy p := by unfold energy; nlinarith
    nlinarith [sq_abs (p.2:ℝ)]
  have h : det p (k-p) = det p k := by simp [det]; ring
  rw [kernel,h,abs_div,abs_of_pos (zero_lt_one.trans_le he),div_le_iff₀ (by linarith),det]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul h3 (h2 k) (abs_nonneg _) (by linarith),mul_le_mul h4 (h1 k) (abs_nonneg _) (by linarith)]

theorem unweight (hm : 12 ≤ m) {z : ℂ} {p : Wave} (hz : ‖z‖ * W m p ≤ a) :
    ‖z‖ ≤ Jw p*a := by
  have := Lpos p
  rw [Jw,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (wle (by omega : 2*2 ≤ m) _) (norm_nonneg _)).trans hz

def loss (m : ℕ) := 2*2^m*(2*mass)
theorem lossPos (m : ℕ) : 0 < loss m := by have := mp; unfold loss; positivity

theorem termSharp (hm : 12 ≤ m) (hu : Cap m a u) (hv : Cap m b v)
    {g h : Test} (y : P) (t : ℝ)
    (hu' : ∀ p, ‖u y t p‖*W m p ≤ g p)
    (hv' : ∀ p, ‖v y t p‖*W m p ≤ h p) (k p : Wave) :
    ‖qterm (u y t) (v y t) k p‖*W m k ≤
      S k*(2*2^m)*(b*(Jw (k-p)*g p)+a*(Jw p*h (k-p))) := by
  let q := k-p
  have e := wAdd m p q
  rw [show p+q=k by unfold q; abel] at e
  have hh := sp k
  rw [qterm,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (kernelSharp p k) (by positivity))
    e (wp _ _).le (by positivity)).trans ?_
  have h1 := mul_le_mul (unweight hm (hv.point y t q)) (hu' p)
    (mul_nonneg (norm_nonneg _) (wp _ _).le) ((norm_nonneg _).trans (unweight hm (hv.point y t q)))
  have h2 := mul_le_mul (unweight hm (hu.point y t p)) (hv' q)
    (mul_nonneg (norm_nonneg _) (wp _ _).le) ((norm_nonneg _).trans (unweight hm (hu.point y t p)))
  have H := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ S k*(2*2^m))
  unfold q at *
  convert H using 1 <;> ring

def conv (u v : Curve P) : Curve P := fun y t k => ∑' p, qterm (u y t) (v y t) k p
theorem convLoad (hm : 12 ≤ m) (hu : Cap m a u) (hv : Cap m b v) :
    Load m (loss m*a*b) (conv u v) := by
  intro y
  obtain ⟨g,hg,G⟩ := hu y
  obtain ⟨h,hh,H⟩ := hv y
  have hs := ((hg.young.scale hh.pos).add (hh.young.scale hg.pos)).scale (by positivity : (0:ℝ) ≤ 2*2^m)
  rw [show 2*2^m*(b*(mass*a)+a*(mass*b)) = loss m*a*b by unfold loss; ring] at hs
  refine ⟨_,hs,?_⟩
  intro t k
  have sq := (qsum (d:=2) le_rfl (hu.dec hm y t) (hv.dec hm y t) k).norm
  have hx : Summable (fun p => Jw (k-p)*g p) := by
    simpa [Function.comp_def] using (Equiv.subLeft k).summable_iff.mpr (hg.avgSum k)
  have ex : ∑' p, Jw (k-p)*g p = avg g k := by
    simpa [avg] using (Equiv.subLeft k).tsum_eq (fun p => Jw p*g (k-p))
  have hy := hh.avgSum k
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm sq) (wp _ _).le).trans ?_
  rw [←sq.tsum_mul_right]
  refine ((sq.mul_right _).tsum_le_tsum (termSharp hm hu hv y t (G t) (H t) k)
    (((hx.mul_left b).add (hy.mul_left a)).mul_left (S k*(2*2^m)))).trans ?_
  rw [((hx.mul_left b).add (hy.mul_left a)).tsum_mul_left,(hx.mul_left b).tsum_add (hy.mul_left a),
    hx.tsum_mul_left,hy.tsum_mul_left,ex,mul_assoc]
  exact le_rfl
theorem convCont [TopologicalSpace P] (hm : 12 ≤ m) (hu : Cap m a u) (hv : Cap m b v)
    (cu : Coeff u) (cv : Coeff v) : Coeff (conv u v) := by
  intro k
  refine continuous_tsum (f := fun p (z : P × ℝ) => qterm (u z.1 z.2) (v z.1 z.2) k p) ?_
    ((sumK k).summable.mul_left (scaleK 2 a b)) ?_
  · intro p; exact continuous_const.mul ((cu p).mul (cv _))
  · intro p z; exact qplain (d:=2) le_rfl (hu.dec hm z.1 z.2) (hv.dec hm z.1 z.2) _ _
theorem convDiff (hm : 12 ≤ m) (hu : Cap m a u) (hv : Cap m b v) {r : ℝ} (hd : Cap m r (u-v)) :
    conv u u - conv v v = conv (u-v) u + conv v (u-v) := by
  funext y t k
  have h1 := hu.dec hm y t
  have h2 := hv.dec hm y t
  have h3 := hd.dec hm y t
  change Dec 3 r (u y t - v y t) at h3
  simp only [Pi.sub_apply,Pi.add_apply,conv]
  rw [←(qsum le_rfl h1 h1 k).tsum_sub (qsum le_rfl h2 h2 k),←(qsum le_rfl h3 h1 k).tsum_add
    (qsum le_rfl h2 h3 k)]
  apply tsum_congr; intro p
  simp only [qterm,Pi.sub_apply]; ring
end XL.NS.PDEFlow
end

/- HeatP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

def damp (a t : ℝ) := exp (-(a*t)) * ∫ s in (0:ℝ)..t, exp (a*s)
def heat (a : ℝ) (f : ℝ → ℂ) (t : ℝ) := exp (-(a*t)) • ∫ s in (0:ℝ)..t, exp (a*s) • f s
theorem cancelExp (x : ℝ) : exp (-x)*exp x = 1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
theorem dampBounds {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ damp a t ∧ damp a t ≤ t ∧ a*damp a t ≤ 1 := by
  have he : Continuous (fun s : ℝ => exp (a*s)) := by fun_prop
  unfold damp
  refine ⟨mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht
    (fun s _ => (Real.exp_pos _).le)),?_,?_⟩
  · have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => exp (a*s)) (a:=0) (b:=t) (C:=exp (a*t)) (by
        intro s hs
        rw [uIoc_of_le ht] at hs
        rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hs.2 ha)
    rw [sub_zero,abs_of_nonneg ht,Real.norm_eq_abs] at H
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans H) (Real.exp_pos _).le).trans
      (by rw [←mul_assoc,cancelExp,one_mul])
  · have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun s => exp (a*s)) (f':=fun s => exp (a*s)*a) (a:=0) (b:=t)
      (fun s _ => by simpa using ((hasDerivAt_id' s).const_mul a).exp)
      ((he.mul continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const,mul_zero,Real.exp_zero] at H
    rw [mul_comm a, mul_assoc, H, mul_sub,cancelExp,mul_one]
    exact sub_le_self _ (Real.exp_pos _).le

theorem shortTime {ν ε : ℝ} (hv : 0 < ν) (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Icc 0 T, ∀ k, damp (ν*energy k) t * S k ≤ ε := by
  let T := min (ε/2) (ν*ε^2/2)
  refine ⟨T,by unfold T; positivity,?_⟩
  intro t ht k
  have hk : 0 ≤ energy k := by unfold energy; positivity
  obtain ⟨hp,hq,hr⟩ := dampBounds (mul_nonneg hv.le hk) ht.1
  let d := damp (ν*energy k) t
  have a : d ≤ ε/2 := hq.trans (ht.2.trans (min_le_left _ _))
  have b : d ≤ ν*ε^2/2 := hq.trans (ht.2.trans (min_le_right _ _))
  have h : d^2*energy k ≤ ε^2/2 := by
    apply le_of_mul_le_mul_left _ hv
    calc
      _ = d*(ν*energy k*d) := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left hr hp
      _ ≤ _ := by linarith
  have h2 : (d*S k)^2 ≤ ε^2 := by
    rw [mul_pow,s2,L]
    nlinarith [pow_le_pow_left₀ hp a 2,sq_nonneg ε]
  exact le_of_sq_le_sq h2 he.le

theorem heatNorm {f : ℝ → ℂ} {a t B : ℝ} (ht : 0 ≤ t) (h : ∀ s, ‖f s‖ ≤ B) :
    ‖heat a f t‖ ≤ damp a t * B := by
  have H := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun s => exp (a*s) • f s)
    (g:=fun s => exp (a*s)*B) ht (Eventually.of_forall (fun s _ => by
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_mul_const] at H
  rw [heat,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,damp,mul_assoc]
  exact mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
theorem heatDeriv {f : ℝ → ℂ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (heat a f) (f t - a • heat a f t) t := by
  have hc : Continuous (fun s => exp (a*s) • f s) := by fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ:=volume) 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd := (((hasDerivAt_id' t).const_mul a).neg.exp).fun_smul hi
  rw [Pi.neg_apply,smul_smul,cancelExp,one_smul,mul_one,mul_neg,neg_smul,mul_comm (exp _),mul_smul,
      ←sub_eq_add_neg] at hd
  exact hd
theorem heatSub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (a t : ℝ) :
    heat a f t - heat a g t = heat a (fun s => f s-g s) t := by
  simp only [heat,smul_sub]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),smul_sub]
theorem heatConj {f : ℝ → ℂ} (hf : Continuous f) (a t : ℝ) :
    heat a (fun s => conj (f s)) t = conj (heat a f t) := by
  have hc : Continuous (fun s => exp (a*s) • f s) := by fun_prop
  have H := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ:=volume) 0 t)
  change (∫ s in (0:ℝ)..t, conj (exp (a*s) • f s)) = conj (∫ s in (0:ℝ)..t, exp (a*s) • f s) at H
  simp only [heat,Complex.real_smul,map_mul,Complex.conj_ofReal] at H ⊢
  rw [H]
end XL.NS.PDEFlow
end

/- MildP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 260000

variable {P : Type} [TopologicalSpace P] {m : ℕ} {a b T ν ε : ℝ} {u v : Curve P}
def realC (u : Curve P) := ∀ y t, RealField (u y t)
def clip (T t : ℝ) := max 0 (min T t)
theorem clipTime (hT : 0 < T) (t : ℝ) : clip T t ∈ Icc 0 T :=
  ⟨le_max_left _ _,max_le hT.le (min_le_left _ _)⟩
theorem clipEq {t : ℝ} (ht : t ∈ Icc 0 T) : clip T t = t := by
  rw [clip,min_eq_right ht.2,max_eq_right ht.1]
def duhamel (ν T : ℝ) (u : Curve P) : Curve P := fun y t p =>
  heat (ν*energy p) (fun s => u y s p) (clip T t)
def linear (ν T : ℝ) (f : P → Field) : Curve P := fun y t p =>
  exp (-(ν*energy p*clip T t)) • f y p
def blast (n : ℤ) : Field := fun p =>
  - (if p = force n then (n:ℂ)/2 else 0) - (if p = -force n then (n:ℂ)/2 else 0)
def ext (n : ℤ) : Curve P := fun _ _ => blast n
def stage (ν T : ℝ) (n : ℤ) (f : P → Field) (u : Curve P) :=
  linear ν T f + duhamel ν T (conv u u + ext n)

theorem sliceCont (cu : Coeff u) (y : P) (p : Wave) : Continuous (fun t => u y t p) :=
  (cu p).comp (continuous_const.prodMk continuous_id)
theorem duhamelCont (cu : Coeff u) : Coeff (duhamel ν T u) := by
  intro k
  let a := ν*energy k
  let f := fun y t => exp (a*t) • u y t k
  have hc : Continuous (Function.uncurry f) :=
    (show Continuous (fun z : P × ℝ => exp (a*z.2)) by fun_prop).smul (cu k)
  have hc' := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ:=volume) (a₀:=0) hc
  have hd : Continuous (fun z : P × ℝ => (z.1,clip T z.2)) := by unfold clip; fun_prop
  have hi : Continuous (fun z : P × ℝ => ∫ s in (0:ℝ)..clip T z.2, f z.1 s) := by
    exact Continuous.comp (g:=fun z : P × ℝ => ∫ s in (0:ℝ)..z.2, f z.1 s) (f:=fun z : P × ℝ => (z.1,clip T z.2)) hc' hd
  have he : Continuous (fun z : P × ℝ => exp (-(a*clip T z.2))) := by unfold clip; fun_prop
  exact he.smul hi

theorem duhamelReal (cu : Coeff u) (ru : realC u) : realC (duhamel ν T u) := by
  intro y t p
  simp only [duhamel,eneg,ru y _ p]
  exact heatConj (sliceCont cu y p) _ _
theorem duhamelSub (cu : Coeff u) (cv : Coeff v) :
    duhamel ν T u - duhamel ν T v = duhamel ν T (u-v) := by
  funext y t p
  exact heatSub (sliceCont cu y p) (sliceCont cv y p) _ _
def Short (ν ε T : ℝ) := ∀ t ∈ Icc 0 T, ∀ k, damp (ν*energy k) t * S k ≤ ε
omit [TopologicalSpace P] in
theorem duhamelCap (hT : 0 < T) (he : 0 < ε) (hs : Short ν ε T) (hu : Load m a u) :
    Cap m (ε*a) (duhamel ν T u) := by
  intro y
  obtain ⟨g,hg,H⟩ := hu y
  refine ⟨_,hg.scale he.le,?_⟩
  intro t p
  have ht := clipTime hT t
  have hp := wp m p
  have hn := heatNorm (f:=fun s => u y s p) (a:=ν*energy p) (B:=S p*g p/W m p)
    ht.1 (fun s => (le_div_iff₀ hp).mpr (H s p))
  refine (mul_le_mul_of_nonneg_right hn hp.le).trans ?_
  rw [←mul_div_assoc,div_mul_cancel₀ _ hp.ne',←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs _ ht _) (hg.nn _)

def Sob (m : ℕ) (a : ℝ) (w : Field) := Size (fun p => ‖w p‖*W m p) a
structure Data (m : ℕ) (a : ℝ) (f : P → Field) : Prop where
  pos : 0 ≤ a
  real : ∀ y, RealField (f y)
  mean : ∀ y, f y 0 = 0
  cont : ∀ p, Continuous (fun y => f y p)
  sob : ∀ y, Sob m a (f y)
variable {f : P → Field} {n : ℤ}
theorem linearCap (hT : 0 < T) (hv : 0 < ν) (D : Data m a f) : Cap m a (linear ν T f) := by
  intro y
  refine ⟨_,D.sob y,?_⟩
  intro t p
  have he : 0 ≤ energy p := by unfold energy; positivity
  have ht := (clipTime hT t).1
  rw [linear,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))) (wp _ _).le
theorem linearCont (D : Data m a f) : Coeff (linear ν T f) := by
  intro p
  exact (show Continuous (fun z : P × ℝ => exp (-(ν*energy p*clip T z.2))) by unfold clip; fun_prop).smul ((D.cont p).comp continuous_fst)
theorem blastSize (n : ℤ) (m : ℕ) : ∃ c, Sob m c (blast n) := by
  let s : Finset Wave := {force n,-force n}
  let g := fun p => ‖blast n p‖*W m p
  have hs : Summable (fun p => g p^2) := summable_of_ne_finset_zero (s:=s) (by
    intro p hp
    simp [s] at hp
    simp [g,blast,hp.1,hp.2])
  refine ⟨√(∑' p, g p^2),sqrt_nonneg _,fun p => mul_nonneg (norm_nonneg _) (wp _ _).le,?_⟩
  intro r
  rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  exact hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
theorem blastReal (n : ℤ) : RealField (blast n) := by
  intro p
  simp only [blast,neg_eq_iff_eq_neg,neg_neg]
  split_ifs <;> simp [map_ofNat]

theorem srcCont (hm : 12 ≤ m) (hu : Cap m b u) (cu : Coeff u) :
    Coeff (conv u u + ext n) := fun p => (convCont hm hu hu cu cu p).add continuous_const
theorem stageCont (hm : 12 ≤ m) (D : Data m a f) (hu : Cap m b u) (cu : Coeff u) :
    Coeff (stage ν T n f u) :=
  fun p => (linearCont D p).add (duhamelCont (srcCont hm hu cu) p)
theorem stageReal (hm : 12 ≤ m) (D : Data m a f) (hu : Cap m b u) (cu : Coeff u) (ru : realC u) :
    realC (stage ν T n f u) := by
  have hs : realC (conv u u + ext n) := by
    intro y t p
    have H := realAdv (ru y t) p
    change adv (u y t) (-p) + blast n (-p) = conj (adv (u y t) p + blast n p)
    rw [H,blastReal n p,map_add]
  intro y t p
  have h := duhamelReal (ν:=ν) (T:=T) (srcCont hm hu cu) hs y t p
  simp only [stage,Pi.add_apply,linear,eneg,D.real y p,h,map_add,Complex.real_smul,Complex.conj_ofReal,map_mul]
end XL.NS.PDEFlow
end

/- FixedP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {P : Type} [TopologicalSpace P] {m : ℕ} {a b T ν ε : ℝ} {u v : Curve P}
def Valid (m : ℕ) (b : ℝ) (u : Curve P) := Cap m b u ∧ Coeff u ∧ realC u
theorem fixed {F : Curve P → Curve P} (hb : 0 < b)
    (pres : ∀ u, Valid m b u → Valid m (b/2) (F u))
    (lip : ∀ u v, Valid m b u → Valid m b v → ∀ r, 0 ≤ r → Cap m r (u-v) →
      Cap m (r/2) (F u-F v)) : ∃ w, Valid m b w ∧ w = F w := by
  let f : ℕ → Curve P := fun i => F^[i] 0
  have f0 : f 0 = 0 := rfl
  have step (i : ℕ) : f (i+1) = F (f i) := Function.iterate_succ_apply' F i _
  have ok (i : ℕ) : Valid m b (f i) := by
    induction i with
    | zero =>
      rw [f0]
      exact ⟨(Cap.zero _ _).mono hb.le,fun _ => continuous_const,by intro y t p; simp⟩
    | succ i ih =>
      rw [step]
      obtain ⟨h,c,r⟩ := pres _ ih
      exact ⟨h.mono (by linarith),c,r⟩
  let d := fun i => f (i+1) - f i
  let r := fun i : ℕ => b/2*(1/2:ℝ)^i
  have rd (i : ℕ) : Cap m (r i) (d i) := by
    induction i with
    | zero =>
      simp only [d,step,f0,sub_zero,r,pow_zero,mul_one]
      exact (pres 0 (ok 0)).1
    | succ i ih =>
      have h := lip _ _ (ok (i+1)) (ok i) (r i) (by unfold r; positivity) ih
      rw [←step,←step] at h
      rw [show r (i+1) = r i/2 by unfold r; rw [pow_succ]; ring]
      exact h
  have hr : HasSum r b := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (b/2) using 1
    ring
  let w := series d
  have cc : Coeff w := coeffSeries rd hr.summable (fun i p => ((ok (i+1)).2.1 p).sub ((ok i).2.1 p))
  have H (y : P) (t : ℝ) (p : Wave) : Summable (fun i => d i y t p) :=
    Summable.of_norm_bounded hr.summable (fun i => (rd i).bound y t p)
  have he (y : P) (t : ℝ) (p : Wave) (i : ℕ) : ∑ j ∈ Finset.range i, d j y t p = f i y t p := by
    have hh := Finset.sum_range_sub (fun j => f j y t p) i
    simpa only [d,Pi.sub_apply,f0,Pi.zero_apply,sub_zero] using hh
  have hw (y : P) (t : ℝ) (p : Wave) : Tendsto (fun i => f i y t p) atTop (𝓝 (w y t p)) := by
    have hh := (H y t p).hasSum.tendsto_sum_nat
    simp_rw [he] at hh
    exact hh
  have val : Valid m b w := by
    have h := capSeries rd hr.summable
    rw [hr.tsum_eq] at h
    refine ⟨h,cc,?_⟩
    intro y t p
    have hh := (Complex.continuous_conj.tendsto _).comp (hw y t p)
    exact tendsto_nhds_unique (hw y t (-p)) (hh.congr' (Eventually.of_forall
      fun i => ((ok i).2.2 y t p).symm))
  have tail (i : ℕ) : Cap m (b*(1/2:ℝ)^i) (w-f i) := by
    have h : HasSum (fun j => r (j+i)) (b*(1/2:ℝ)^i) := by
      convert hr.mul_right ((1/2:ℝ)^i) using 1
      funext j; unfold r; rw [pow_add,mul_assoc]
    have hs := capSeries (u := fun j => d (j+i)) (fun j => rd (j+i)) h.summable
    rw [h.tsum_eq] at hs
    have eq : w-f i = series (fun j => d (j+i)) := by
      funext y t p
      have hh := (H y t p).sum_add_tsum_nat_add i
      rw [he] at hh
      exact sub_eq_iff_eq_add.mpr ((hh.symm).trans (add_comm _ _))
    rw [eq]; exact hs
  refine ⟨w,val,?_⟩
  funext y t p
  have H0 : Tendsto (fun i : ℕ => b*(1/2:ℝ)^i / 2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).const_mul b).div_const 2
  have H1 : Tendsto (fun i => f (i+1) y t p) atTop (𝓝 (F w y t p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H0
      (fun i => norm_nonneg _) ?_
    intro i
    dsimp only
    rw [step,norm_sub_rev]
    exact (lip w _ val (ok i) _ (by positivity) (tail i)).bound y t p
  exact tendsto_nhds_unique ((hw y t p).comp (tendsto_add_atTop_nat 1)) H1
end XL.NS.PDEFlow
end

/- LipP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {P : Type} [TopologicalSpace P] {m : ℕ} {a b T ν ε : ℝ} {u v : Curve P}
    {f g : P → Field} {n : ℤ}

def StrongLip (m : ℕ) (f : P → Field) (u : Curve P) :=
  ∀ y z d, Sob m d (f y - f z) → ∀ t, Sob m (2*d) (u y t - u z t)

theorem contract (hm : 12 ≤ m) (hv : 0 < ν) (hT : 0 < T) (he : 0 < ε) (hs : Short ν ε T)
    (h2 : ε*(4*loss m*b) ≤ 1) (hu : Cap m b u) (cu : Coeff u) (hw : Cap m b v) (cv : Coeff v)
    {r d : ℝ} (hr : 0 ≤ r) (h : Cap m r (u-v)) (hd : ∀ y, Sob m d (f y - g y)) :
    Cap m (d+r/2) (stage ν T n f u - stage ν T n g v) := by
  have H : Cap m d (linear ν T f - linear ν T g) := by
    intro y
    refine ⟨_,hd y,?_⟩
    intro t p
    have hE : 0 ≤ energy p := by unfold energy; positivity
    have ht := (clipTime hT t).1
    simp only [Pi.sub_apply,linear,←smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))) (wp _ _).le
  unfold stage
  rw [add_sub_add_comm,duhamelSub (srcCont hm hu cu) (srcCont hm hw cv),
    add_sub_add_right_eq_sub,convDiff hm hu hw h]
  have hq := (convLoad hm h hu).add (convLoad hm hw h)
  exact H.add ((duhamelCap hT he hs hq).mono (by linarith [mul_le_mul_of_nonneg_right h2 hr]))

theorem fixedLip (hm : 12 ≤ m) (hv : 0 < ν) (hT : 0 < T) (he : 0 < ε) (hs : Short ν ε T)
    (h2 : ε*(4*loss m*b) ≤ 1) (hu : Cap m b u) (cu : Coeff u) (eq : u = stage ν T n f u) :
    StrongLip m f u := by
  intro y z d hd t
  let U := fun y (_ : Unit) => u y
  let F := fun y (_ : Unit) => f y
  have hU (y : P) : Cap m b (U y) := fun _ => hu y
  have cU (y : P) : Coeff (U y) :=
    fun p => (sliceCont cu y p).comp continuous_snd
  have eU (y : P) : U y = stage ν T n (F y) (U y) := by
    funext a
    exact congrFun eq y
  have hb : 0 ≤ b := by obtain ⟨_,h,_⟩ := hu y; exact h.pos
  have hp := hd.pos
  let R := fun i : ℕ => 2*d + (b+b)*(1/2:ℝ)^i
  have H (i : ℕ) : Cap m (R i) (U y - U z) := by
    induction i with
    | zero =>
      have h : Cap m b (-U z) := by
        intro a
        obtain ⟨g,hg,e⟩ := hu z
        refine ⟨g,hg,?_⟩
        simpa [U] using e
      rw [sub_eq_add_neg]
      exact ((hU y).add h).mono (by unfold R; simp; linarith)
    | succ i ih =>
      have h := contract (n:=n) (f:=F y) (g:=F z) hm hv hT he hs h2 (hU y) (cU y) (hU z)
        (cU z) (by unfold R; positivity) ih (d:=d) (fun _ => hd)
      rw [←eU y,←eU z] at h
      rw [show R (i+1) = d+R i/2 by unfold R; rw [pow_succ]; ring]
      exact h
  refine ⟨by positivity,fun p => mul_nonneg (norm_nonneg _) (wp _ _).le,?_⟩
  intro s
  simp only [mul_pow,w2]
  rw [←mul_pow (2:ℝ) d]
  have h : Tendsto (fun i => R i ^ 2) atTop (𝓝 ((2*d)^2)) := by
    simpa [R] using (((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).const_mul (b+b)).const_add (2*d)).pow 2
  exact ge_of_tendsto h (Eventually.of_forall fun i => (H i).sob () t s)
end XL.NS.PDEFlow
end

/- SolverP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {P : Type} [TopologicalSpace P] {m : ℕ} {a b T ν ε : ℝ} {u v : Curve P}
    {f : P → Field} {n : ℤ}
theorem picard (n : ℤ) (hv : 0 < ν) (hm : 12 ≤ m) (D : Data m a f) :
    ∃ (T : ℝ) (w : Curve P), 0 < T ∧ Valid m (2*(a+1)) w ∧ w = stage ν T n f w ∧ StrongLip m f w := by
  obtain ⟨c,hc⟩ := blastSize n m
  have ha := D.pos
  have hL := lossPos m
  have hp := hc.pos
  let B := 2*(a+1)
  have hB : 0 < B := by unfold B; positivity
  let A := loss m*B*B+c+4*loss m*B+1
  have hA : 0 < A := by unfold A; positivity
  let ε := 1/A
  have he : 0 < ε := by unfold ε; positivity
  have h1 : ε*(loss m*B*B+c) ≤ 1 := by
    rw [show ε = 1/A by rfl,one_div,inv_mul_eq_div,div_le_one hA]
    unfold A; linarith [mul_pos hL hB]
  have h2 : ε*(4*loss m*B) ≤ 1 := by
    rw [show ε = 1/A by rfl,one_div,inv_mul_eq_div,div_le_one hA]
    unfold A; linarith [mul_pos (mul_pos hL hB) hB]
  obtain ⟨T,hT,hs⟩ := shortTime hv he
  have hf : Cap m c (ext n : Curve P) := fun _ => ⟨_,hc,fun _ _ => le_rfl⟩
  have H : ∃ w, Valid m B w ∧ w = stage ν T n f w := by
    apply fixed hB
    · rintro u ⟨hu,cu,ru⟩
      have h := (linearCap hT hv D).add (duhamelCap hT he hs ((convLoad hm hu hu).add hf.load))
      exact ⟨h.mono (by unfold B at *; linarith),stageCont hm D hu cu,stageReal hm D hu cu ru⟩
    · rintro u v ⟨hu,cu,_⟩ ⟨hv,cv,_⟩ r hr h
      unfold stage
      rw [add_sub_add_left_eq_sub,duhamelSub (srcCont hm hu cu) (srcCont hm hv cv),
        add_sub_add_right_eq_sub,convDiff hm hu hv h]
      have hq := (convLoad hm h hu).add (convLoad hm hv h)
      exact (duhamelCap hT he hs hq).mono (by linarith [mul_le_mul_of_nonneg_right h2 hr])
  obtain ⟨w,hw,eq⟩ := H
  exact ⟨T,w,hT,hw,eq,fixedLip hm hv hT he hs h2 hw.1 hw.2.1 eq⟩

omit [TopologicalSpace P] in
theorem atZero (hT : 0 < T) (eq : u = stage ν T n f u) (y : P) : u y 0 = f y := by
  rw [eq]
  funext k
  simp [stage,linear,duhamel,heat,clip,hT.le]
theorem meanZero (hn : 3 ≤ n) (D : Data m a f) (eq : u = stage ν T n f u) (y : P) (t : ℝ) :
    u y t 0 = 0 := by
  have H (s : ℝ) : conv u u y s 0 = 0 := by
    unfold conv; rw [← tsum_zero (α:=ℂ) (β:=Wave)]; apply tsum_congr
    intro p
    have e : det p (0-p) = 0 := by simp [det]; ring
    simp only [qterm,kernel,e,zero_div,Complex.ofReal_zero,zero_mul]
  have hf : (0:Wave) ≠ force n := by
    intro h; have := congrArg Prod.snd h; simp [force] at this; omega
  have he : (0:Wave) ≠ -force n := by simpa using Ne.symm hf
  have hb : blast n 0 = 0 := by simp only [blast,ite_eq_right hf,ite_eq_right he,neg_zero,sub_zero]
  rw [eq]
  simp [stage,linear,duhamel,heat,D.mean,H,ext,hb]
theorem equation (hm : 12 ≤ m) (hu : Cap m b u) (cu : Coeff u) (eq : u = stage ν T n f u)
    (y : P) : D T (u y) (fun t => rhs univ n ν (u y t)) := by
  intro t ht k
  let a := ν*energy k
  let src : ℝ → ℂ := fun s => conv u u y s k + blast n k
  let U := fun s => exp (-(a*s)) • f y k + heat a src s
  have e (s : ℝ) (hs : s ∈ Icc 0 T) : u y s k = U s := by
    have E := congrArg (fun w : Curve P => w y s k) eq
    simpa only [stage,Pi.add_apply,linear,duhamel,clipEq hs, ext,U,src,a] using E
  change HasDerivWithinAt (fun s => u y s k) (rhs univ n ν (u y t) k) (Icc 0 T) t
  have h := ((((hasDerivAt_id' t).const_mul a).neg.exp).smul_const (f y k)).fun_add
    (heatDeriv (show Continuous src from sliceCont (srcCont (n:=n) hm hu cu) _ _) a t)
  have H : HasDerivAt U (src t - a • U t) t := by
    simp only [Pi.neg_apply,mul_one,neg_smul,mul_comm (exp _),mul_smul] at h
    unfold U
    rw [smul_add]
    convert h using 1
    abel
  have L := H.hasDerivWithinAt.congr e (e t ht)
  rw [←e t ht] at L
  have he : rhs univ n ν (u y t) k = src t - a • u y t k := by
    change _ = (adv (u y t) k + blast n k) - (ν*energy k) • u y t k
    simp only [rhs,project,mem_univ,ite_true,blast,Complex.real_smul]
    abel
  rw [he]
  exact L
/-- A common time for an arbitrary parameterized, coefficientwise continuous
family of real mean-zero Fourier data in a bounded Sobolev ball. -/
theorem solve (hn : 3 ≤ n) (hv : 0 < ν) (hm : 12 ≤ m) (D : Data m a f) :
    ∃ (T : ℝ) (w : Curve P), 0 < T ∧ Coeff w ∧ Cap m (2*(a+1)) w ∧ realC w ∧ StrongLip m f w ∧
      (∀ y t, w y t 0 = 0) ∧ (∀ y, w y 0 = f y) ∧
      ∀ y, NS.D T (w y) (fun t => rhs univ n ν (w y t)) := by
  obtain ⟨T,w,hT,⟨hw,cw,rw1⟩,eq,lip⟩ := picard n hv hm D
  exact ⟨T,w,hT,cw,hw,rw1,lip,meanZero hn D eq,atZero hT eq,equation hm hw cw eq⟩
end XL.NS.PDEFlow
end

/- ChartP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {n : ℤ} {m : ℕ} {I : ℝ}

theorem chartMean (hn : 3 ≤ n) (x : PDE.Space n) : smooth n m I x 0 = 0 := by
  have v : vertical n x.2.2.1 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h := posPole hn i
    simp [doublet,pole,Prod.ext_iff,h.ne,h.ne']
  have hf : n ≠ 0 := by omega
  simp [smooth,v,ansatz,PDE.bg,posCoeff,Square.upper,force,Prod.ext_iff,Ne.symm hf,
    Xmap,Ymap,row]
theorem chartReal (hn : 3 ≤ n) (x : PDE.Space n) : RealField (smooth n m I x) := by
  intro p
  by_cases hp : p = 0
  · simp [hp,chartMean hn]
  have e : Square.upper (-p) ↔ ¬ Square.upper p := by
    obtain ⟨a,b⟩ := p
    simp [Square.upper,Prod.ext_iff] at hp ⊢; omega
  have hb : PDE.bg n m I x.2.2.2 (-p) = conj (PDE.bg n m I x.2.2.2 p) := by
    by_cases h : Square.upper p <;> simp [PDE.bg,e,h]
  have hz (q : Wave) (z : ℂ) : doublet q z (-p) = conj (doublet q z p) := by
    simp only [doublet,neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> simp [add_comm]
  have hr := rowReal (t:=1) (l:=1) (by decide) (by decide) (pair 4 0) (pair 4 2) x.1 p
  have hy := rowReal (t:=n-1) (l:=1) (by omega) (by decide)
    (-(reflect (pair 4 2))) (reflect (pair 4 0)) x.2.1 p
  simp only [smooth,ansatz,vertical,hb,hz,Xmap,Ymap,LinearMap.smul_apply,hr,hy,
    Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,map_sum]
theorem chartCont (n : ℤ) (m : ℕ) (I : ℝ) (p : Wave) :
    Continuous (fun x : PDE.Space n => smooth n m I x p) := by
  have hc (i : Idx n) : Continuous (fun x : PDE.Space n => x.2.2.2 i) :=
    (show Continuous (fun r : Tail n => r i) from (lp.lipschitzWith_one_eval 2 i).continuous).comp
      (show Continuous (fun x : PDE.Space n => x.2.2.2) by fun_prop)
  have hb : Continuous (fun x : PDE.Space n => PDE.bg n m I x.2.2.2 p) := by
    unfold PDE.bg posCoeff
    split_ifs <;> fun_prop
  have hx := (Xmap p).continuous_of_finiteDimensional
  have hy := (Ymap n p).continuous_of_finiteDimensional
  have hz : Continuous (fun x : PDE.Space n => vertical n x.2.2.1 p) := by
    apply continuous_finsetSum
    intro i _
    have h := (√(shell n i) • pair 2 0).continuous_of_finiteDimensional
    unfold doublet ampV
    split_ifs <;> fun_prop
  unfold smooth ansatz
  fun_prop

open Classical in
def part (r : Tail n) (b : Bool) (p : Wave) : ℝ :=
  if h : Square.upper p ∧ ¬ special n p then ‖r (some (⟨p,h⟩,b))‖^2 else 0
theorem partPos (r : Tail n) (b : Bool) (p : Wave) : 0 ≤ part r b p := by
  unfold part; split <;> positivity
theorem partBound (r : Tail n) (b : Bool) (s : Finset Wave) :
    ∑ p ∈ s, part r b p ≤ ‖r‖^2 := by
  let e := fun p : Other n => some (p,b)
  have he : Function.Injective e := by intro i j h; simpa [e] using h
  have H := (seqSum r).summable.comp_injective he
  have eq : part r b ∘ (Subtype.val : Other n → Wave) = (fun i => ‖r i‖^2) ∘ e := by
    funext p; simp [part,p.property,e]
  have h : HasSum (part r b) (∑' p : Other n, ‖r (e p)‖^2) := by
    apply (Function.Injective.hasSum_iff (Subtype.val_injective (p:=fun p => Square.upper p ∧ ¬ special n p)) ?_).mp
    · rw [eq]; exact H.hasSum
    · intro p hp
      have hh : ¬(Square.upper p ∧ ¬ special n p) := fun h => hp ⟨⟨p,h⟩,rfl⟩
      simp [part,hh]
  refine (h.summable.sum_le_tsum s (fun p _ => partPos r b p)).trans ?_
  rw [h.tsum_eq,←(seqSum r).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj e he (fun i _ => sq_nonneg _) (fun _ => le_rfl) H (seqSum r).summable
theorem posSize (r : Tail n) (p : Wave) (hp : p ≠ force n) :
    ‖posCoeff n m I r p‖^2 * L p ^ m ≤ part r false p + part r true p := by
  unfold posCoeff part
  rw [ite_eq_right hp]
  split
  · have he : 0 ≤ energy p := by unfold energy; positivity
    have hl := Lpos p
    have h (x y : ℝ) : ‖(x:ℂ)+Complex.I*y‖^2 = ‖x‖^2+‖y‖^2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply,sq]
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by positivity),h]
    rw [show 1 + energy p = L p by rfl]
    rw [pow_succ]
    field_simp
    unfold L
    nlinarith [sq_nonneg ‖r (some (⟨p,by assumption⟩,false))‖,
      sq_nonneg ‖r (some (⟨p,by assumption⟩,true))‖]
  · simp


theorem outside (hn : 3 ≤ n) (x : PDE.Space n) (p : Wave) (hp : p ∉ grid (n+4)) :
    smooth n m I x p = PDE.bg n m I x.2.2.2 p := by
  have v : vertical n x.2.2.1 p = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val < 4 := i.isLt
    have h : pole n i ∈ grid (n+4) := by simp [grid,pole,height,Prod.ext_iff]; omega
    have a : p ≠ pole n i := fun e => hp (e ▸ h)
    have b : p ≠ -pole n i := fun e => hp (e ▸ (gridNeg _ _).mpr h)
    simp [doublet,a,b]
  rw [smooth,v,add_zero]
  obtain ⟨a,b⟩ := p
  simp [grid,Prod.ext_iff] at hp
  simp only [ansatz,Xmap,Ymap,row,Prod.mk.injEq]
  split_ifs <;> first | omega | simp
def dust (r : Tail n) (p : Wave) := part r false p + part r true p
theorem dustPos (r : Tail n) (p : Wave) : 0 ≤ dust r p := add_nonneg (partPos ..) (partPos ..)
theorem dustSum (r : Tail n) (s : Finset Wave) : ∑ p ∈ s, dust r p ≤ 2*‖r‖^2 := by
  unfold dust; rw [Finset.sum_add_distrib,two_mul]; exact add_le_add (partBound ..) (partBound ..)
theorem bgSize (hn : 3 ≤ n) (r : Tail n) (p : Wave) (hp : p ∉ grid (n+4)) :
    ‖PDE.bg n m I r p‖^2 * L p ^ m ≤ dust r p + dust r (-p) := by
  have h : force n ∈ grid (n+4) := by simp [grid,force,Prod.ext_iff]; omega
  unfold PDE.bg
  split
  · exact (posSize r p (fun e => hp (e ▸ h))).trans (le_add_of_nonneg_right (dustPos ..))
  · have hl : L p = L (-p) := by simp [L,energy]
    rw [RCLike.norm_conj,hl]
    exact (posSize r (-p) (fun e => hp ((gridNeg _ _).mp (e ▸ h)))).trans
      (le_add_of_nonneg_left (dustPos ..))


def budget (m : ℕ) (I : ℝ) (x : PDE.Space n) : ℝ :=
  (∑ p ∈ grid (n+4), ‖smooth n m I x p‖^2 * L p ^ m) + 4*‖x.2.2.2‖^2
theorem budgetBound (hn : 3 ≤ n) (x : PDE.Space n) (s : Finset Wave) :
    ∑ p ∈ s, ‖smooth n m I x p‖^2 * L p ^ m ≤ budget m I x := by
  let r := x.2.2.2
  let g := fun p => ‖smooth n m I x p‖^2 * L p ^ m
  have H (p : Wave) : g p ≤ (if p ∈ grid (n+4) then g p else 0) +
      (dust r p + dust r (-p)) := by
    split
    · exact le_add_of_nonneg_right (add_nonneg (dustPos ..) (dustPos ..))
    · rename_i hp
      unfold g; rw [zero_add,outside hn x p hp]; exact bgSize hn r p hp
  refine (Finset.sum_le_sum (s:=s) (fun p _ => H p)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_add_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg (fun p h => (Finset.mem_filter.mp h).2)
    intro p _ _
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (Lpos _).le _)
  · have e := dustSum r (s.image Neg.neg)
    rw [Finset.sum_image (neg_injective.injOn)] at e
    change _ ≤ 4*‖r‖^2
    linarith [dustSum r s]
theorem chartData (hn : 3 ≤ n) (m : ℕ) (I : ℝ) (x : PDE.Space n) :
    ∃ (R a : ℝ), 0 < R ∧ Data m a (fun y : Metric.closedBall x R => smooth n m I y.val) := by
  have c : Continuous (budget (n:=n) m I) := by
    have hc := chartCont n m I
    unfold budget
    fun_prop
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (c.continuousAt.preimage_mem_nhds (Iio_mem_nhds
      (show budget m I x < budget m I x + 1 by linarith)))
  have hp := budgetBound (m:=m) (I:=I) hn x ∅
  simp only [Finset.sum_empty] at hp
  refine ⟨R,√(budget m I x+1),hR,Real.sqrt_nonneg _,fun y => chartReal hn _,
    fun y => chartMean hn _,fun p => (chartCont n m I p).comp continuous_subtypeVal,?_⟩
  intro y
  refine ⟨Real.sqrt_nonneg _,fun p => mul_nonneg (norm_nonneg _) (wp _ _).le,?_⟩
  intro s
  simp only [mul_pow,w2,Real.sq_sqrt (by linarith : 0 ≤ budget m I x + 1)]
  exact (budgetBound hn y.val s).trans (le_of_lt (show budget m I y.val < budget m I x+1 from hr y.property))
end XL.NS.PDEFlow
end

/- FullP -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {n : ℤ} {m : ℕ} {I ν : ℝ} {P : Type} [TopologicalSpace P]

def Strong (m : ℕ) (u : ℝ → Field) :=
  ∀ t : ℝ, Tendsto (fun s => ∑' p, ‖u s p - u t p‖^2 * L p ^ m) (𝓝 t) (𝓝 0)

theorem strong {a : ℝ} {u : Curve P} (hu : Cap m a u) (cu : Coeff u) (y : P) :
    Strong m (u y) := by
  intro t
  obtain ⟨g,hg,h⟩ := hu y
  have H := hg.scale (by norm_num : (0:ℝ) ≤ 2)
  have ss : Summable (fun p => (2*g p)^2) := summable_of_sum_le (fun _ => sq_nonneg _) H.partials
  let f := fun (s : ℝ) (p : Wave) => ‖u y s p - u y t p‖^2 * L p ^ m
  have c (p : Wave) : Continuous (fun s => f s p) :=
    (((sliceCont cu y p).sub continuous_const).norm.pow 2).mul continuous_const
  have h0 : ∑' p, f t p = 0 := by simp [f]
  rw [← h0]
  refine tendsto_tsum_of_dominated_convergence ss (fun p => (c p).tendsto t) (Eventually.of_forall ?_)
  intro s p
  have hl := Lpos p
  rw [Real.norm_of_nonneg (by positivity),←w2,←mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (wp _ _).le)
  refine (mul_le_mul_of_nonneg_right (norm_sub_le ..) (wp _ _).le).trans ?_
  rw [add_mul,two_mul]
  exact add_le_add (h s p) (h t p)

abbrev BallData (m : ℕ) (a : ℝ) := {w : Field // RealField w ∧ w 0 = 0 ∧ Sob m a w}

theorem wholeBall (hn : 3 ≤ n) (hv : 0 < ν) (hm : 12 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    ∃ (T : ℝ) (u : Curve (BallData m a)), 0 < T ∧ Coeff u ∧ Cap m (2*(a+1)) u ∧ StrongLip m Subtype.val u ∧
      ∀ y, Strong m (u y) ∧ u y 0 = y.val ∧
        (∀ t, RealField (u y t) ∧ u y t 0 = 0) ∧
        D T (u y) (fun t => rhs univ n ν (u y t)) := by
  have h : Data m a (fun y : BallData m a => y.val) :=
    ⟨ha,fun y => y.property.1,fun y => y.property.2.1,
      fun p => (continuous_apply p).comp continuous_subtypeVal,fun y => y.property.2.2⟩
  obtain ⟨T,u,hT,c,b,r,lip,z,h0,d⟩ := solve hn hv hm h
  exact ⟨T,u,hT,c,b,lip,fun y => ⟨strong b c y,h0 y,fun t => ⟨r y t,z y t⟩,d y⟩⟩

theorem chartFlow (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν) (I : ℝ) (x : PDE.Space n) :
    ∃ (T R : ℝ) (w : Curve (PDE.Space n)), Flow w univ n ν T R x ∧ HBound m x R T w ∧
      (∀ y, dist y x ≤ R → w y 0 = smooth n m I y) ∧ ∀ y, Strong m (w y) := by
  obtain ⟨R,a,hR,h⟩ := chartData hn m I x
  obtain ⟨T,u,hT,c,b,r,lip,z,h0,d⟩ := solve hn hv hm h
  let pick : PDE.Space n → Metric.closedBall x R := fun y =>
    if hy : dist y x ≤ R then ⟨y,hy⟩ else ⟨x,Metric.mem_closedBall_self hR.le⟩
  have good (y : PDE.Space n) (hy : dist y x ≤ R) : (pick y).val = y := by simp [pick,hy]
  have cp : ContinuousOn pick (Metric.closedBall x R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : (Metric.closedBall x R).domRestrict pick = id := by
      funext y; exact Subtype.ext (good y.val y.property)
    rw [eq]; exact continuous_id
  let w : Curve (PDE.Space n) := fun y => u (pick y)
  have j : Joint x R T w := by
    intro p
    have H := cp.comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (region x R T) (Metric.closedBall x R) from fun _ h => h.1)
    exact (c p).comp_continuousOn (H.prodMk continuous_snd.continuousOn)
  refine ⟨T,R,w,⟨hT,hR,j,fun y _ t _ => r _ t,fun y _ t _ => z _ t,
    fun _ _ _ _ _ hp => False.elim (hp (mem_univ _)),fun y _ => d (pick y)⟩,
    ⟨_,fun y _ t _ s => b.sob (pick y) t s⟩,?_,fun y => strong b c (pick y)⟩
  intro y hy
  exact (h0 (pick y)).trans (congrArg (smooth n m I) (good y hy))

/-- Full-lattice forecast from the interior condition alone, at any fixed injection. -/
theorem forecast (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν) (x : PDE.Space n)
    (hx : (PDE.flow n hn m ν I hv).report x ∈ interior (range (PDE.flow n hn m ν I hv).report)) :
    ∃ (T R : ℝ) (w : Curve (PDE.Space n)), Flow w univ n ν T R x ∧ HBound m x R T w ∧
      (∀ y, dist y x ≤ R → w y 0 = smooth n m I y) ∧ (∀ y, Strong m (w y)) ∧
      actual 1 n T R w x := by
  obtain ⟨T,R,w,F,hb,h0,s⟩ := chartFlow hn hm hv I x
  exact ⟨T,R,w,F,hb,h0,s,actualFull hn hm hv hx F hb h0⟩

/-- A sharp interior example with the same constructed flow witnessing both rates. -/
theorem sharp (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m) (ν : ℝ) (hv : 0 < ν) :
    let M := PDE.flow n hn m ν 0 hv
    ∃ z : Z sizes, z 3 = 0 ∧ M.report (center n z) ∈ interior (range M.report) ∧
      ∃ (T R : ℝ) (w : Curve (PDE.Space n)), Flow w univ n ν T R (center n z) ∧
       HBound m (center n z) R T w ∧
       (∀ y, dist y (center n z) ≤ R → w y 0 = smooth n m 0 y) ∧ (∀ y, Strong m (w y)) ∧
       actual 2 n T R w (center n z) := by
  obtain ⟨z,hz,hi,H⟩ := actualSharpFull n hn m hm ν hv
  obtain ⟨T,R,w,F,hb,h0,s⟩ := chartFlow hn hm hv 0 (center n z)
  exact ⟨z,hz,hi,T,R,w,F,hb,h0,s,H T R w F hb h0⟩
end XL.NS.PDEFlow
end

/- Kernel dependency report -/

-- Source module XLStability
/-! # Independent stability argument for the full Fourier ODE
This comparison does not assume the trajectories are fixed points. -/
noncomputable section
namespace XL.NS.PDEFlow
open Square PDE Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {a b d r T ν : ℝ} {n : ℤ}

def factor (a b : ℝ) := 2*(a+b)*mass
theorem advLip {u v : Field} (hu : Dec 3 a u) (hv : Dec 3 b v)
    (h : ∀ p, ‖u p-v p‖ ≤ d) (k : Wave) :
    ‖adv u k - adv v k‖ ≤ factor a b * S k * d := by
  have H {w : Field} {c : ℝ} (hw : Dec 3 c w) (p : Wave) : ‖w p‖ ≤ c*Jw p := by
    have := Lpos p
    rw [Jw,←div_eq_mul_one_div,le_div_iff₀ (by positivity)]
    exact hw.lower (by decide : 2 ≤ 3) p
  have hp := sp k
  have hd := (norm_nonneg _).trans (h k)
  have f (p : Wave) :
      ‖term u k p - term v k p‖ ≤ 2*S k*d*(a*Jw p+b*Jw (k-p)) := by
    let q := k-p
    have eq : u p*u q - v p*v q = u p*(u q-v q)+(u p-v p)*v q := by ring
    have e : ‖u p*u q - v p*v q‖ ≤ d*(a*Jw p+b*Jw q) := by
      rw [eq]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul,mul_add,mul_comm d (a*_)]
      exact add_le_add (mul_le_mul (H hu p) (h q) (norm_nonneg _) ((norm_nonneg _).trans (H hu p)))
        (mul_le_mul (h p) (H hv q) (norm_nonneg _) hd)
    unfold term
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc (2*S k)]
    exact mul_le_mul (kernelSharp p k) e (norm_nonneg _) (by positivity)
  have hs := ((termSum ⟨a,hu.nn,hu⟩ k).sub (termSum ⟨b,hv.nn,hv⟩ k)).norm
  have js' : Summable (fun p => Jw (k-p)) := (Equiv.subLeft k).summable_iff.mpr js
  have eq : ∑' p, Jw (k-p) = mass := (Equiv.subLeft k).tsum_eq Jw
  unfold adv
  rw [←(termSum ⟨a,hu.nn,hu⟩ k).tsum_sub (termSum ⟨b,hv.nn,hv⟩ k)]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum f
    (((js.mul_left a).add (js'.mul_left b)).mul_left (2*S k*d))).trans ?_)
  rw [((js.mul_left a).add (js'.mul_left b)).tsum_mul_left,(js.mul_left a).tsum_add
    (js'.mul_left b),js.tsum_mul_left,js'.tsum_mul_left,eq]
  unfold factor mass; exact le_of_eq (by ring)

theorem compareExp {z g : ℝ → ℂ} {A c B : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (g t - c • z t) (Icc 0 T) t)
    (hi : ‖z 0‖ ≤ B)
    (hg : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ (c+A)*B*exp (A*t)) :
    ∀ t ∈ Icc 0 T, ‖z t‖ ≤ B*exp (A*t) := by
  let f := fun t => exp (c*t) • z t
  have hf (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt f (exp (c*t) • g t) (Icc 0 T) t := by
    have H := (((hasDerivAt_id' t).const_mul c).exp.hasDerivWithinAt).smul (hd t ht)
    simp only [mul_one,smul_sub,smul_smul,sub_add_cancel] at H
    exact H
  have hb (t : ℝ) : HasDerivAt (fun s => B*exp ((c+A)*s)) ((c+A)*B*exp ((c+A)*t)) t := by
    convert (((hasDerivAt_id' t).const_mul (c+A)).exp.const_mul B) using 1
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (show ContinuousOn f (Icc 0 T) from fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (show ‖f 0‖ ≤ B*exp ((c+A)*0) by simpa [f] using hi) hb
  have e (t : ℝ) : exp ((c+A)*t) = exp (c*t)*exp (A*t) := by rw [add_mul,Real.exp_add]
  intro t ht
  have hh := h (by
    intro s hs
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,e]
    exact (mul_le_mul_of_nonneg_left (hg s (Ico_subset_Icc_self hs)) (Real.exp_pos _).le).trans
      (le_of_eq (by ring))) ht
  unfold f at hh
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,e,mul_left_comm B] at hh
  exact le_of_mul_le_mul_left hh (Real.exp_pos _)


def growth (ν a b : ℝ) := ν + factor a b ^ 2 / ν

theorem stability {u v : ℝ → Field} (hv : 0 < ν) (hT : 0 ≤ T)
    (hu : D T u (fun t => rhs univ n ν (u t)))
    (hw : D T v (fun t => rhs univ n ν (v t)))
    (bu : ∀ t ∈ Icc 0 T, Dec 3 a (u t)) (bw : ∀ t ∈ Icc 0 T, Dec 3 b (v t))
    (h0 : ∀ p, ‖u 0 p - v 0 p‖ ≤ d) :
    ∀ t ∈ Icc 0 T, ∀ k, ‖u t k - v t k‖ ≤ 2*d*exp (growth ν a b*t) := by
  let A := growth ν a b
  have ha := (bu 0 (left_mem_Icc.mpr hT)).nn
  have hb := (bw 0 (left_mem_Icc.mpr hT)).nn
  have hd := (norm_nonneg _).trans (h0 0)
  have hA : 0 < A := by unfold A growth; positivity
  have rate (k : Wave) : 2*(factor a b*S k) ≤ ν*energy k + A := by
    apply le_of_mul_le_mul_left _ hv
    unfold A growth
    have H := sq_nonneg (ν*S k-factor a b)
    rw [mul_add ν, mul_add ν ν, mul_div_cancel₀ _ hv.ne']
    nlinarith only [H, congrArg (fun x => ν^2*x) (s2 k |>.trans (show L k = 1+energy k by rfl))]
  let R := fun i : ℕ => 2*d + (a+b)*(1/2:ℝ)^i
  have iter (i : ℕ) : ∀ t ∈ Icc 0 T, ∀ k, ‖u t k-v t k‖ ≤ R i*exp (A*t) := by
    induction i with
    | zero =>
      intro t ht k
      have e : 1 ≤ exp (A*t) := Real.one_le_exp_iff.mpr (mul_nonneg hA.le ht.1)
      refine (norm_sub_le ..).trans ((add_le_add ?_ ?_).trans
        ((show a+b ≤ R 0 by unfold R; simp; linarith).trans (le_mul_of_one_le_right
          (by unfold R; positivity) e)))
      · simpa using (bu t ht).lower (show 0 ≤ 3 by decide) k
      · simpa using (bw t ht).lower (show 0 ≤ 3 by decide) k
    | succ i ih =>
      intro t ht k
      let g := fun t => adv (u t) k - adv (v t) k
      let c := ν*energy k
      apply compareExp (z:=fun t => u t k - v t k) (g:=g) (c:=c) (A:=A) _ _ _ t ht
      · intro s hs
        have h := (hu s hs k).sub (hw s hs k)
        change HasDerivWithinAt _ (g s - c • (u s k-v s k)) _ _
        convert h using 1
        simp only [rhs,project,mem_univ,ite_true,g,c,Complex.real_smul]
        ring
      · exact (h0 k).trans (by unfold R; linarith [show 0 ≤ (a+b)*(1/2:ℝ)^(i+1) by positivity])
      · intro s hs
        have e : R (i+1) = d+R i/2 := by unfold R; rw [pow_succ]; ring
        have hc : 0 ≤ c := by unfold c energy; positivity
        have hr : 0 ≤ R i := by unfold R; positivity
        refine (advLip (bu s hs) (bw s hs) (ih s hs) k).trans ?_
        rw [← mul_assoc,e]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        change _ ≤ (ν*energy k+A)*_
        linarith only [mul_le_mul_of_nonneg_right (rate k) hr,mul_nonneg (add_nonneg hc hA.le) hd]
  intro t ht k
  have h : Tendsto (fun i : ℕ => R i*exp (A*t)) atTop (𝓝 (2*d*exp (A*t))) := by
    simpa [R] using (((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).const_mul (a+b)).const_add (2*d)).mul_const (exp (A*t))
  exact ge_of_tendsto h (Eventually.of_forall fun i => iter i t ht k)


def Bounded (m : ℕ) (T : ℝ) (u : ℝ → Field) :=
  ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ s : Finset Wave, ∑ k ∈ s, ‖u t k‖^2 * L k^m ≤ M

theorem boundedDec {u : ℝ → Field} {m : ℕ} (hm : 6 ≤ m) (h : Bounded m T u) :
    ∃ a : ℝ, ∀ t ∈ Icc 0 T, Dec 3 a (u t) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨√M,?_⟩
  intro t ht k
  apply Real.le_sqrt_of_sq_le
  have H := hM t ht {k}
  rw [Finset.sum_singleton] at H
  rw [mul_pow,←pow_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (L1 k) hm) (sq_nonneg _)).trans H

/-- Uniqueness among bounded solutions of the original mode ODE, independent of
the iteration, its envelope radius and the parameter space. -/
theorem unique {u v : ℝ → Field} {m : ℕ} (hm : 6 ≤ m) (hv : 0 < ν) (hT : 0 ≤ T)
    (hu : D T u (fun t => rhs univ n ν (u t)))
    (hw : D T v (fun t => rhs univ n ν (v t)))
    (bu : Bounded m T u) (bw : Bounded m T v) (h0 : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  obtain ⟨a,ha⟩ := boundedDec hm bu
  obtain ⟨b,hb⟩ := boundedDec hm bw
  have h := stability hv hT hu hw ha hb (d:=0) (by simp [h0])
  intro t ht
  funext k
  simpa [sub_eq_zero] using h t ht k

/-- The forecast solver over the entire closed Sobolev ball is single valued
even against competitors satisfying just a uniform weighted energy bound. -/
theorem wellPosedBall {m : ℕ} (hn : 3 ≤ n) (hv : 0 < ν) (hm : 12 ≤ m) (ha : 0 ≤ a) :
    ∃ (T : ℝ) (u : Curve (BallData m a)), 0 < T ∧ Coeff u ∧ Cap m (2*(a+1)) u ∧ StrongLip m Subtype.val u ∧
      ∀ y, Strong m (u y) ∧ u y 0 = y.val ∧
        (∀ t, RealField (u y t) ∧ u y t 0 = 0) ∧
        D T (u y) (fun t => rhs univ n ν (u y t)) ∧
        ∀ v, v 0 = y.val → Bounded m T v → D T v (fun t => rhs univ n ν (v t)) →
          EqOn (u y) v (Icc 0 T) := by
  obtain ⟨T,u,hT,c,b,lip,H⟩ := wholeBall hn hv hm ha
  refine ⟨T,u,hT,c,b,lip,?_⟩
  intro y
  obtain ⟨s,h0,r,h⟩ := H y
  refine ⟨s,h0,r,h,?_⟩
  intro v hv0 bv dv
  exact unique (by omega : 6 ≤ m) hv hT.le h dv ⟨_,fun t _ => b.sob y t⟩ bv (h0.trans hv0.symm)
end XL.NS.PDEFlow
end
