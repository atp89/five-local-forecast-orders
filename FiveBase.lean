module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.PSeries

@[expose] public section

-- Source module XLForecast
/-! # Local forecast ambiguity in two-dimensional Kolmogorov flow
See the accompanying audit for the precise scope and conventions. -/

/- Geometry -/
noncomputable section
namespace XL
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace
set_option maxHeartbeats 800000
/-- Sections suffice even when measurability of the full image is unknown.
The measure on arbitrary subsets is the induced outer measure. -/
theorem slices {S : Set (ℝ × ℝ)} {a b h : ℝ} (hh : 0 ≤ h)
    (hs : ∀ x ∈ Icc a b, ∃ l u : ℝ, h ≤ u-l ∧ ∀ y ∈ Icc l u, (x,y) ∈ S) :
    ENNReal.ofReal (h * (b-a)) ≤ volume S := by
  let T := toMeasurable volume S
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  have eq : volume S = volume T := (measure_toMeasurable S).symm
  rw [eq, Measure.volume_eq_prod, Measure.prod_apply ht, ENNReal.ofReal_mul hh,
    ← Real.volume_Icc, ← setLIntegral_const]
  refine le_trans (setLIntegral_mono' measurableSet_Icc ?_) (setLIntegral_le_lintegral _ _)
  intro x hx
  obtain ⟨l,u,hu,hy⟩ := hs x hx
  refine le_trans (ENNReal.ofReal_le_ofReal hu) ?_
  rw [← Real.volume_Icc]
  exact measure_mono (fun y h' => subset_toMeasurable volume S (hy y h'))

theorem unitKernel {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (f : V →ₗ[ℝ] W) (h : Module.finrank ℝ W < Module.finrank ℝ V) :
    ∃ u : V, ‖u‖ = 1 ∧ f u = 0 := by
  have hn : f.ker ≠ ⊥ := fun he => h.not_ge
    (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he))
  obtain ⟨u,hu,hnz⟩ := (Submodule.ne_bot_iff _).mp hn
  change f u = 0 at hu
  refine ⟨‖u‖⁻¹ • u, ?_, by rw [map_smul, hu, smul_zero]⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev V := E 4
theorem perp (x y : V) : ∃ u : V, ‖u‖ = 1 ∧ ⟪x,u⟫ = 0 ∧ ⟪y,u⟫ = 0 := by
  obtain ⟨u,hu,h⟩ := unitKernel ((innerₗ V x).prod (innerₗ V y))
    (by simp [Module.finrank_prod, finrank_euclideanSpace])
  exact ⟨u,hu,congrArg Prod.fst h,congrArg Prod.snd h⟩

def horizontal (l m : V →ₗ[ℝ] ℝ) (D : ℝ) (x y : V) := l x + m y - D * ⟪x,y⟫

/-- Only one semicircle of first-block perturbations is needed. -/
theorem spanH (l m : V →ₗ[ℝ] ℝ) (x y : V) (D r : ℝ) (hr : 0 ≤ r) :
    ∃ a b : ℝ, 2 * D * r^2 ≤ b-a ∧ ∀ t ∈ Icc a b,
      ∃ u v : V, ‖u‖ = r ∧ ‖v‖ = r ∧ ⟪x,u⟫ = 0 ∧ ⟪y,v⟫ = 0 ∧
        horizontal l m D (x+u) (y+v) = t := by
  obtain ⟨p,hp,hx,hy⟩ := perp x y
  obtain ⟨q,hq,hxq,hpq⟩ := perp x p
  let w := fun t : ℝ => (r * cos t) • p + (r * sin t) • q
  have hn (t : ℝ) : ‖w t‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    unfold w
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hpq,
      norm_smul,norm_smul,hp,hq,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,
      sq_abs,sq_abs]
    nlinarith [congrArg (fun z => r^2*z) (sin_sq_add_cos_sq t)]
  have hw (t : ℝ) : ⟪x,w t⟫ = 0 := by
    simp [w, inner_add_right, real_inner_smul_right, hx, hxq]
  let F := fun (s t : ℝ) => horizontal l m D (x+w t) (y+s • p)
  have hc (s : ℝ) : Continuous (F s) := by
    unfold F horizontal w
    have cl := l.continuous_of_finiteDimensional
    have cm := m.continuous_of_finiteDimensional
    fun_prop
  have gap : F r π - F r 0 + (F (-r) 0 - F (-r) π) = 4*D*r^2 := by
    simp only [F,horizontal,w,cos_pi,sin_pi,cos_zero,sin_zero,mul_zero,
      map_add,map_smul,smul_eq_mul,inner_add_right,inner_add_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hp]
    ring
  obtain ⟨s,a,b,hs,hb,hit⟩ : ∃ s a b : ℝ, |s| = r ∧ 2*D*r^2 ≤ b-a ∧
      Icc a b ⊆ F s '' Icc 0 π := by
    rcases le_total (2*D*r^2) (F r π - F r 0) with h|h
    · exact ⟨r,_,_,abs_of_nonneg hr,h,intermediate_value_Icc pi_pos.le (hc r).continuousOn⟩
    · exact ⟨-r,F (-r) π,F (-r) 0,by rw [abs_neg,abs_of_nonneg hr],by linarith,
        intermediate_value_Icc' pi_pos.le (hc (-r)).continuousOn⟩
  refine ⟨a,b,hb,fun t ht => ?_⟩
  obtain ⟨j,_,hj⟩ := hit ht
  exact ⟨w j,s • p,hn j,by rw [norm_smul,Real.norm_eq_abs,hs,hp,mul_one],hw j,
    by rw [real_inner_smul_right,hy,mul_zero],hj⟩
end XL
end

/- Blend -/
noncomputable section
namespace XL
open Real Set
set_option maxHeartbeats 600000
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem blend (x y : B) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    ∃ b : B, ‖b‖^2 = (1-s^2)*‖x‖^2 + s^2*‖y‖^2 ∧ dist b x ≤ s*(‖x‖+‖y‖) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨s • y,by simp [norm_smul,abs_of_nonneg hs,mul_pow],
      by simp [norm_smul,abs_of_nonneg hs]⟩
  have hp := norm_pos_iff.mpr hx
  let r := √((1-s^2)*‖x‖^2 + s^2*‖y‖^2)
  have hn : 0 ≤ r := sqrt_nonneg _
  have hn' : 0 ≤ 1 - s^2 := by nlinarith
  have he : r^2 = (1-s^2)*‖x‖^2 + s^2*‖y‖^2 := sq_sqrt (by positivity)
  refine ⟨(r/‖x‖) • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne',he]
  rw [dist_eq_norm,show (r/‖x‖) • x - x = (r/‖x‖ - 1) • x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
    show |r/‖x‖ - 1| * ‖x‖ = |(r/‖x‖ - 1) * ‖x‖| by rw [abs_mul,abs_of_pos hp], sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  have h1 : (r-‖x‖)^2 ≤ |r^2-‖x‖^2| := by
    rcases le_total r ‖x‖ with h|h
    · nlinarith [neg_le_abs (r^2-‖x‖^2)]
    · nlinarith [le_abs_self (r^2-‖x‖^2)]
  have h2 : |r^2-‖x‖^2| ≤ (s*(‖x‖+‖y‖))^2 := by
    rw [he]; apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (s*‖x‖),sq_nonneg (s*‖y‖),
      show 0 ≤ s^2*‖x‖*‖y‖ by positivity]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  exact h1.trans h2

theorem blendPi {ι : Type} [Fintype ι] {G : ι → Type}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (x y : (i : ι) → G i) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    ∃ b : (i : ι) → G i, (∀ i, ‖b i‖^2 = (1-s^2)*‖x i‖^2 + s^2*‖y i‖^2) ∧
      dist b x ≤ s*(‖x‖+‖y‖) := by
  choose b hb h using fun i => blend (x i) (y i) hs ht
  exact ⟨b,hb,(dist_pi_le_iff (by positivity)).mpr fun i => (h i).trans
    (mul_le_mul_of_nonneg_left (add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm y i)) hs)⟩
end XL
end

/- Moment -/
noncomputable section
namespace XL
open Real Function
set_option maxHeartbeats 1500000
abbrev J := Fin 4
def tri (a b c : ℝ) := (b-a)*(c-a)*(c-b)
def beta (d : J → ℝ) : J → ℝ :=
  ![-tri (d 1) (d 2) (d 3), tri (d 0) (d 2) (d 3),
    -tri (d 0) (d 1) (d 3), tri (d 0) (d 1) (d 2)]
def spread (d : J → ℝ) :=
  tri (d 0) (d 1) (d 2) * (d 3-d 0) * (d 3-d 1) * (d 3-d 2)
def Ordered (d : J → ℝ) := d 0 < d 1 ∧ d 1 < d 2 ∧ d 2 < d 3
theorem spread_pos {d : J → ℝ} (hd : Ordered d) : 0 < spread d := by
  rcases hd with ⟨h,k,l⟩
  unfold spread tri
  repeat' first | apply mul_pos | linarith
theorem moments (d : J → ℝ) (j : ℕ) (hj : j ≤ 3) :
    ∑ i, d i ^ j * beta d i = if j = 3 then spread d else 0 := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [Fin.sum_univ_four,beta,tri,spread] <;> ring

def budget (d : J → ℝ) (i : J) := 1 + |beta d i|
def amp (d : J → ℝ) (t : ℝ) (i : J) := budget d i + t * beta d i
theorem amp_bound (d : J → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : J) :
    0 ≤ amp d t i ∧ amp d t i ≤ 2 * budget d i := by
  have hh : |t * beta d i| ≤ |beta d i| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  unfold amp budget
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem signs (f : (J → ℝ) → ℝ)
    (mid : ∀ (s : J → ℝ) (i : J), s i = 0 →
      f (update s i 1) + f (update s i (-1)) = 2*f s) :
    ∃ s : J → ℝ, (∀ i, |s i| = 1) ∧ f 0 ≤ f s := by
  suffices aux : ∀ A : Finset J, ∃ s : J → ℝ,
      (∀ i, |s i| = if i ∈ A then 1 else 0) ∧ f 0 ≤ f s by
    simpa using aux Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨0,fun i => by simp, le_rfl⟩
  | @insert i A hi ih =>
    obtain ⟨s,hs,h⟩ := ih
    have hz : s i = 0 := by simpa [hi] using hs i
    obtain ⟨a,ha,hle⟩ : ∃ a : ℝ, |a| = 1 ∧ f s ≤ f (update s i a) := by
      by_cases h1 : f s ≤ f (update s i 1)
      · exact ⟨1,by simp,h1⟩
      · exact ⟨-1,by simp,by linarith [mid s i hz]⟩
    refine ⟨update s i a,fun k => ?_,h.trans hle⟩
    by_cases hk : k = i
    · subst k; simp [ha]
    · simp [hk, hs k]
end XL
end

/- Vertical -/
noncomputable section
namespace XL
open Function Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
abbrev Z (k : J → ℕ) := (i : J) → E (k i)
abbrev Lin (k : J → ℕ) := (i : J) → E (k i) →ₗ[ℝ] ℝ
variable {k : J → ℕ}
def admissible (L : Lin k) := ∀ i, 2 ≤ k i ∧ (L i = 0 ∨ 3 ≤ k i)
def Separate (T : Z k → ℝ) : Prop := ∀ (z : Z k) (i : J) (u : E (k i)),
    T (update z i (z i + u)) + T (update z i (z i - u)) = 2*T z
def zm (d : J → ℝ) (j : ℕ) (z : Z k) := ∑ i, d i ^ j * ‖z i‖ ^ 2
def zl (L : Lin k) (z : Z k) := ∑ i, L i (z i)
def bump (d : J → ℝ) (j : ℕ) := ∑ i, d i ^ j * budget d i
def curve (b w : Z k) (d : J → ℝ) (r : ℝ) (s : J → ℝ) (t : ℝ) : Z k :=
  fun i => b i + (s i * r * √(amp d t i)) • w i

theorem dirs {L : Lin k} (h : admissible L) (b : Z k) :
    ∃ w : Z k, ∀ i, ‖w i‖ = 1 ∧ ⟪b i,w i⟫ = 0 ∧ L i (w i) = 0 := by
  refine Classical.axiomOfChoice (β := fun i => E (k i)) (r := fun i u => ‖u‖ = 1 ∧ ⟪b i,u⟫ = 0 ∧ L i u = 0) ?_
  intro i
  obtain ⟨hd,ha⟩ := h i
  rcases ha with hl|hd'
  · obtain ⟨u,hu,ho⟩ := unitKernel (innerₗ (E (k i)) (b i))
      (by simp [finrank_euclideanSpace]; omega)
    exact ⟨u,hu,ho,by rw [hl]; rfl⟩
  · obtain ⟨u,hu,ho⟩ := unitKernel ((innerₗ (E (k i)) (b i)).prod (L i))
      (by simp [Module.finrank_prod,finrank_euclideanSpace]; omega)
    exact ⟨u,hu,congrArg Prod.fst ho,congrArg Prod.snd ho⟩

theorem curve_mid {T : Z k → ℝ} (h : Separate T) (b w : Z k)
    (d : J → ℝ) (r t : ℝ) (s : J → ℝ) (i : J) (hi : s i = 0) :
    T (curve b w d r (update s i 1) t) + T (curve b w d r (update s i (-1)) t) =
      2*T (curve b w d r s t) := by
  let z := curve b w d r s t
  let u := (r * √(amp d t i)) • w i
  have p : curve b w d r (update s i 1) t = update z i (z i + u) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [z,u,curve,hi]
    · simp [z,curve,hj]
  have n : curve b w d r (update s i (-1)) t = update z i (z i - u) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [z,u,curve,hi,sub_eq_add_neg]
    · simp [z,curve,hj]
  rw [p,n]
  exact h z i u

theorem inc {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] {b u : B}
    (ho : ⟪b,u⟫ = 0) : ‖b+u‖^2 = ‖b‖^2 + ‖u‖^2 := by
  rw [norm_add_sq_real,ho]; ring

theorem vertical (d : J → ℝ) (r ν : ℝ) (hr : 0 ≤ r)
    (b : Z k) (L : Lin k) (hl : admissible L)
    (T : Z k → ℝ) (hc : Continuous T) (ht : Separate T) :
    ∃ l u : ℝ, 2*ν*r^2*spread d ≤ u-l ∧ ∀ p ∈ Icc l u, ∃ z : Z k,
      zl L z = zl L b ∧ (∀ j : ℕ, j ≤ 2 → zm d j z = zm d j b + r^2*bump d j) ∧
      (∀ i, ‖z i - b i‖ ≤ r * √(2 * budget d i)) ∧ T z - 2*ν*zm d 3 z = p := by
  obtain ⟨w,hw⟩ := dirs hl b
  let F := fun (s : J → ℝ) => T (curve b w d r s 0) - T (curve b w d r s 1)
  obtain ⟨s,hs,hf⟩ := signs F (by
    intro a i ha
    unfold F
    linarith [curve_mid ht b w d r 0 a i ha,curve_mid ht b w d r 1 a i ha])
  have hf0 : F 0 = 0 := by unfold F; apply sub_eq_zero.mpr; congr 1; funext i; simp [curve]
  let z := curve b w d r s
  have dist (t : ℝ) (i : J) : ‖z t i - b i‖ = r * √(amp d t i) := by
    simp [z,curve,norm_smul,hs i,abs_of_nonneg hr,(hw i).1]
  have mom (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) (j : ℕ) (hj : j ≤ 3) :
      zm d j (z t) = zm d j b + r^2*bump d j +
        r^2*t*(if j = 3 then spread d else 0) := by
    rw [← moments d j hj]
    unfold zm bump
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have ho : ⟪b i,z t i - b i⟫ = 0 := by
      simp [z,curve,real_inner_smul_right,(hw i).2.1]
    have hi := inc ho
    rw [add_sub_cancel,dist,mul_pow,Real.sq_sqrt (amp_bound d h i).1] at hi
    rw [hi]
    unfold amp
    ring
  let P := fun t => T (z t) - 2*ν*zm d 3 (z t)
  have cp : Continuous P := by
    have cz : Continuous z := by unfold z curve amp; fun_prop
    unfold P zm
    fun_prop
  refine ⟨P 1,P 0,?_,fun p hp => ?_⟩
  · unfold P
    rw [mom 0 (by simp) 3 le_rfl,mom 1 (by simp) 3 le_rfl, ite_eq_left rfl]
    rw [hf0] at hf
    change 0 ≤ T (z 0) - T (z 1) at hf
    linarith
  obtain ⟨t,htt,hp'⟩ := intermediate_value_Icc' zero_le_one cp.continuousOn hp
  refine ⟨z t,?_,?_,?_,hp'⟩
  · unfold zl
    apply Finset.sum_congr rfl
    intro i _
    simp [z,curve,(hw i).2.2]
  · intro j hj
    simpa [show j ≠ 3 by omega] using mom t htt j (by omega)
  · intro i
    rw [dist]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (amp_bound d htt i).2) hr
end XL
end

/- Model -/
noncomputable section
namespace XL
open Set MeasureTheory Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
abbrev State (k : J → ℕ) (R : Type) := V × V × Z k × R
/-- Fixed measured cosine. The Y block uses reflected kinetic coordinates. -/
structure Model (k : J → ℕ) (R : Type) where
  A : ℝ
  B : ℝ
  d : J → ℝ
  D : ℝ
  ν : ℝ
  order : Ordered d
  pos : 0 < D
  visc : 0 < ν
  rest : ℕ → R → ℝ
  c : R → ℝ
  l : R → V →ₗ[ℝ] ℝ
  m : R → V →ₗ[ℝ] ℝ
  L : R → Lin k
  adm : ∀ a, admissible (L a)
  T : V → V → R → Z k → ℝ
  cont : ∀ x y a, Continuous (T x y a)
  sep : ∀ x y a, Separate (T x y a)

namespace Model
variable {k : J → ℕ} {R : Type} (M : Model k R)
def mom (j : ℕ) (x : State k R) :=
  M.A^j*‖x.1‖^2 + M.B^j*‖x.2.1‖^2 + zm M.d j x.2.2.1 + M.rest j x.2.2.2
def report (x : State k R) (j : Fin 3) := M.mom j.val x
def output (x : State k R) : ℝ × ℝ :=
  let a := x.2.2.2
  (M.c a + horizontal (M.l a) (M.m a) M.D x.1 x.2.1 + zl (M.L a) x.2.2.1,
   M.T x.1 x.2.1 a x.2.2.1 - 2*M.ν*M.mom 3 x)
def reserve (j : ℕ) := M.A^j + M.B^j + bump M.d j
variable [MetricSpace R]
def reachable (x : State k R) (δ : ℝ) :=
  M.output '' {y | M.report y = M.report x ∧ dist y x ≤ δ}
def pace := 1 + ∑ i, √(2 * budget M.d i)
omit [MetricSpace R] in
theorem pace_one : 1 ≤ M.pace := by unfold pace; exact le_add_of_nonneg_right (by positivity)
omit [MetricSpace R] in
theorem pace_ge (i : J) : √(2*budget M.d i) ≤ M.pace := by
  have h := Finset.single_le_sum (f := fun j => √(2 * budget M.d j))
    (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
  unfold pace; linarith

theorem areaOfRoom (x b : State k R) (δ r : ℝ) (hr : 0 ≤ r)
    (room : ∀ j : ℕ, j ≤ 2 → M.mom j b + r^2*M.reserve j = M.mom j x)
    (near : r*M.pace + dist b x ≤ δ) :
    ENNReal.ofReal (4*M.ν*M.D*spread M.d*r^4) ≤ volume (M.reachable x δ) := by
  obtain ⟨X,Y,Z₀,a⟩ := b
  let c := M.c a + zl (M.L a) Z₀
  obtain ⟨l,u,gap,hit⟩ := spanH (M.l a) (M.m a) X Y M.D r hr
  have hh : 0 ≤ 2*M.ν*r^2*spread M.d :=
    by have := M.visc; have := spread_pos M.order; positivity
  refine le_trans (b := ENNReal.ofReal ((2*M.ν*r^2*spread M.d) * ((c+u)-(c+l))))
    (ENNReal.ofReal_le_ofReal ?_) (slices hh ?_)
  · convert mul_le_mul_of_nonneg_left gap hh using 1 <;> ring
  intro t ht
  obtain ⟨v,w,hv,hw,hX,hY,he⟩ := hit (t-c) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let X' := X + v
  let Y' := Y + w
  let offset := 2*M.ν*(M.A^3*‖X'‖^2 + M.B^3*‖Y'‖^2 + M.rest 3 a)
  obtain ⟨p,q,hpq,hz⟩ := vertical M.d r M.ν hr Z₀ (M.L a) (M.adm a)
    (M.T X' Y' a) (M.cont X' Y' a) (M.sep X' Y' a)
  refine ⟨p-offset,q-offset,by linarith, fun y hy => ?_⟩
  obtain ⟨z,hL,hm,hd,hT⟩ := hz (y+offset) ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine ⟨(X',Y',z,a),⟨?_,?_⟩,?_⟩
  · funext j
    have hj : j.val ≤ 2 := by omega
    unfold report
    rw [← room j.val hj]
    simp only [mom,X',Y',inc hX,inc hY,hv,hw,hm j.val hj,reserve]
    ring
  · refine (dist_triangle _ (X,Y,Z₀,a) _).trans ((add_le_add_left ?_ _).trans near)
    have hrr : r ≤ r*M.pace := le_mul_of_one_le_right hr M.pace_one
    have hnn := hr.trans hrr
    simp only [Prod.dist_eq,max_le_iff,dist_self]
    exact ⟨by unfold X'; rwa [dist_eq_norm,add_sub_cancel_left,hv],
      by unfold Y'; rwa [dist_eq_norm,add_sub_cancel_left,hw],
      (dist_pi_le_iff hnn).mpr fun i => by
        rw [dist_eq_norm]; exact (hd i).trans (mul_le_mul_of_nonneg_left (M.pace_ge i) hr),hnn⟩
  · apply Prod.ext
    · simp only [output,hL,X',Y',he]
      unfold c; ring
    · simp only [output,mom]
      unfold offset at hT
      linarith
end Model
end XL
end

/- QuarticArea -/
noncomputable section
namespace XL.Model
open Set MeasureTheory Real
set_option maxHeartbeats 1300000
variable {k : J → ℕ} {R : Type} [MetricSpace R] (M : Model k R)

def Blendable : Prop := ∀ a b : R, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∃ c : R, dist c a ≤ s*C ∧ ∀ j : ℕ, j ≤ 2 →
      M.rest j c = (1-s^2)*M.rest j a + s^2*M.rest j b

theorem interpolate (h : M.Blendable) (x y : State k R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∃ b : State k R,
      dist b x ≤ s*C ∧ ∀ j : ℕ, j ≤ 2 →
        M.mom j b = (1-s^2)*M.mom j x + s^2*M.mom j y := by
  obtain ⟨c,hc,hm⟩ := h x.2.2.2 y.2.2.2
  let C := (‖x.1‖+‖y.1‖)+(‖x.2.1‖+‖y.2.1‖)+(‖x.2.2.1‖+‖y.2.2.1‖)+c
  refine ⟨C,by unfold C; positivity,fun s hs ht => ?_⟩
  obtain ⟨X,hX,dX⟩ := blend x.1 y.1 hs ht
  obtain ⟨Y,hY,dY⟩ := blend x.2.1 y.2.1 hs ht
  obtain ⟨z,hz,dz⟩ := blendPi x.2.2.1 y.2.2.1 hs ht
  obtain ⟨a,da,ha⟩ := hm s hs ht
  refine ⟨(X,Y,z,a),?_,fun j hj => ?_⟩
  · simp only [Prod.dist_eq,max_le_iff]
    have h1 := norm_nonneg x.1
    have h2 := norm_nonneg y.1
    have h3 := norm_nonneg x.2.1
    have h4 := norm_nonneg y.2.1
    have h5 := norm_nonneg x.2.2.1
    have h6 := norm_nonneg y.2.2.1
    refine ⟨dX.trans ?_, dY.trans ?_, dz.trans ?_, da.trans ?_⟩ <;>
      apply mul_le_mul_of_nonneg_left _ hs <;> unfold C <;> linarith
  have ez : zm M.d j z = (1-s^2)*zm M.d j x.2.2.1 + s^2*zm M.d j y.2.2.1 := by
    unfold zm
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hz]; ring
  simp only [mom,hX,hY,ez,ha j hj]
  ring

omit [MetricSpace R] in
theorem room (x : State k R) (hx : M.report x ∈ interior (range M.report)) :
    ∃ e : ℝ, 0 < e ∧ ∃ y : State k R, ∀ j : ℕ, j ≤ 2 →
      M.mom j y = M.mom j x - e^2*M.reserve j := by
  let f := fun (t : ℝ) (i : Fin 3) => M.report x i - t^2*M.reserve i.val
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = M.report x := by ext i; simp [f]
  have h := (isOpen_interior.preimage hc).mem_nhds
    (show (0:ℝ) ∈ f ⁻¹' interior (range M.report) from show f 0 ∈ interior (range M.report) by rw [h0]; exact hx)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  have hp := half_pos hε
  have hy : f (ε/2) ∈ interior (range M.report) := he
    (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]; linarith)
  obtain ⟨y,ey⟩ := interior_subset hy
  exact ⟨ε/2,hp,y,fun j hj => congrFun ey ⟨j,by omega⟩⟩

def Lower (x : State k R) (c δ₀ : ℝ) :=
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ENNReal.ofReal (c*δ^4) ≤ volume (M.reachable x δ)

theorem quartic (h : M.Blendable) (x : State k R)
    (hx : M.report x ∈ interior (range M.report)) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ M.Lower x c δ₀ := by
  obtain ⟨e,he,y,hy⟩ := M.room x hx
  obtain ⟨C,hC,hb⟩ := M.interpolate h x y
  let L := e*M.pace+C
  have hL : 0 < L := by
    have hp : 0 < M.pace := lt_of_lt_of_le zero_lt_one M.pace_one
    unfold L; positivity
  refine ⟨4*M.ν*M.D*spread M.d*(e/L)^4,L,?_,hL,fun δ hδ hsmall => ?_⟩
  · have := M.visc; have := M.pos; have := spread_pos M.order; positivity
  let s := δ/L
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨b,hd,hm⟩ := hb s hs.le ((div_le_one hL).mpr hsmall)
  have heq : 4*M.ν*M.D*spread M.d*(e/L)^4*δ^4 = 4*M.ν*M.D*spread M.d*(s*e)^4 :=
    by unfold s; ring
  rw [heq]
  apply M.areaOfRoom x b δ (s*e) (by positivity)
  · intro j hj
    rw [hm j hj,hy j hj]; ring
  · calc
      _ ≤ s*e*M.pace+s*C := by linarith
      _ = s*L := by unfold L; ring
      _ = δ := div_mul_cancel₀ _ hL.ne'

def spectral {ι : Type} [Fintype ι] (nodes : ι → ℝ) (j : ℕ) (x : ι → ℝ) :=
    ∑ i, nodes i ^ j * ‖x i‖ ^ 2

theorem finiteBlend {ι : Type} [Fintype ι] (N : Model k (ι → ℝ)) (nodes : ι → ℝ)
    (hs : N.rest = spectral nodes) : N.Blendable := by
  intro a b
  refine ⟨‖a‖+‖b‖,by positivity,fun s h1 h2 => ?_⟩
  obtain ⟨c,hc,hd⟩ := blendPi a b h1 h2
  refine ⟨c,hd,fun j _ => ?_⟩
  rw [hs]
  unfold spectral
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc]; ring
end XL.Model
end

/- Lattice -/
noncomputable section
namespace XL.Square
open Function Real Set
open scoped ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 900000
abbrev Wave := ℤ × ℤ
def grid (K : ℤ) := ((Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K)).erase ((0,0) : Wave)
def energy (p : Wave) : ℝ := (p.1:ℝ)^2 + (p.2:ℝ)^2
def det (p q : Wave) : ℝ := (p.2:ℝ)*q.1 - (p.1:ℝ)*q.2
def kernel (p q : Wave) : ℝ := det p q / energy p
def dims : J → ℕ := ![2,2,4,4]
def shells (K : ℤ) : J → ℝ := ![1,4,energy (K,K-1),energy (K,K)]
def B (n : ℤ) : ℝ := energy (1,n-1)
def D (n : ℤ) : ℝ := (1/2 - 1/B n) * √2 * √(B n)
theorem order {K : ℤ} (h : 3 ≤ K) : Ordered (shells K) := by
  have hh : (3:ℝ) ≤ K := by exact_mod_cast h
  simp [Ordered,shells,energy]
  constructor <;> nlinarith
theorem posD {n : ℤ} (h : 3 ≤ n) : 0 < D n := by
  have hh : (3:ℝ) ≤ n := by exact_mod_cast h
  have hb : 2 < B n := by simp [B,energy]; nlinarith
  have hp := lt_trans (by norm_num : (0:ℝ)<2) hb
  have hd : 0 < 1/2 - 1/B n := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hb)
  unfold D; positivity

def line (i : J) (K : ℤ) (p : Wave) : Prop :=
  (i = 0 ∧ p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1)) ∨
  (i = 1 ∧ p.1 = 0 ∧ (p.2 = 2 ∨ p.2 = -2)) ∨
  (i = 2 ∧ (p.1 = K ∨ p.1 = -K) ∧ (p.2 = K-1 ∨ p.2 = -(K-1))) ∨
  (i = 3 ∧ (p.1 = K ∨ p.1 = -K) ∧ (p.2 = K ∨ p.2 = -K))
theorem edge {K : ℤ} (hK : 3 ≤ K) {p q r : Wave} {i : J}
    (hp : line i K p) (hq : line i K q) (hr : r ∈ grid K)
    (h : p+q+r = 0) : p.1 = 0 ∧ q.1 = 0 ∧ r.1 = 0 := by
  obtain ⟨px,py⟩ := p
  obtain ⟨qx,qy⟩ := q
  obtain ⟨rx,ry⟩ := r
  simp [grid,Prod.ext_iff] at hr
  simp [Prod.ext_iff] at h
  simp only [line] at hp hq
  rcases hp with ⟨rfl,hp⟩|⟨rfl,hp⟩|⟨rfl,hp⟩|⟨rfl,hp⟩ <;> norm_num at hq <;> omega

theorem noRepeat {K : ℤ} (hK : 3 ≤ K) {p q r : Wave} (i : J)
    (hp : p ∈ grid K) (hq : q ∈ grid K) (hr : r ∈ grid K)
    (h : p+q+r = 0) (hn : det p q ≠ 0) :
    (¬line i K p ∧ ¬line i K q) ∨ (¬line i K p ∧ ¬line i K r) ∨
    (¬line i K q ∧ ¬line i K r) := by
  have a : line i K p → line i K q → False := by
    intro u v
    obtain ⟨e,f,_⟩ := edge hK u v hr h
    exact hn (by simp [det,e,f])
  have b : line i K p → line i K r → False := by
    intro u v
    obtain ⟨e,_,f⟩ := edge hK u v hq (by rw [add_right_comm]; exact h)
    exact hn (by simp [det,e,f])
  have c : line i K q → line i K r → False := by
    intro u v
    obtain ⟨f,_,e⟩ := edge hK u v hp (by rw [add_comm _ p,← add_assoc]; exact h)
    exact hn (by simp [det,e,f])
  tauto

def Tsum (K : ℤ) (w : Wave → ℂ) : ℝ :=
  ∑ p ∈ grid K, ∑ q ∈ grid K,
    if -(p+q) ∈ grid K then
      energy (-(p+q)) * kernel p q * (w p*w q*w (-(p+q))).re else 0

def field {k : J → ℕ} (a : Wave → ℂ) (F : (i : J) → Wave → E (k i) →ₗ[ℝ] ℂ)
    (z : Z k) (p : Wave) := a p + ∑ i, F i p (z i)
theorem separateSum {K : ℤ} (hK : 3 ≤ K) {k : J → ℕ} (a : Wave → ℂ)
    (F : (i : J) → Wave → E (k i) →ₗ[ℝ] ℂ)
    (supp : ∀ i p, ¬line i K p → F i p = 0) :
    Separate (fun z => Tsum K (field a F z)) := by
  intro z i u
  let zp := update z i (z i + u)
  let zn := update z i (z i - u)
  let w := field a F z
  have shift (p : Wave) (v : E (k i)) :
      field a F (update z i (z i + v)) p = w p + F i p v := by
    unfold w field
    rw [add_assoc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => F j p (z j)) (Finset.mem_univ i),update_self,map_add]
    have e : ∑ j ∈ Finset.univ.erase i, F j p (update z i (z i + v) j) =
        ∑ j ∈ Finset.univ.erase i, F j p (z j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [update_of_ne (Finset.mem_erase.mp hj).1]
    rw [e]; abel
  have shift' (p : Wave) : field a F zn p = w p - F i p u := by
    unfold zn; rw [sub_eq_add_neg,shift,map_neg,sub_eq_add_neg]
  simp only [Tsum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs with h
  · by_cases hn : det p q = 0
    · simp [kernel,hn]
    let r := -(p+q)
    have eq : field a F zp p*field a F zp q*field a F zp r +
        field a F zn p*field a F zn q*field a F zn r = 2*(w p*w q*w r) := by
      unfold zp
      rw [shift,shift,shift,shift',shift',shift']
      rcases noRepeat hK i hp hq h (add_neg_cancel _) hn with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
      all_goals simp only [r,supp _ _ e,supp _ _ f,LinearMap.zero_apply]; ring
    have e := congrArg Complex.re eq
    rw [Complex.add_re, two_mul, Complex.add_re] at e
    change energy r * kernel p q * (field a F zp p*field a F zp q*field a F zp r).re +
      energy r * kernel p q * (field a F zn p*field a F zn q*field a F zn r).re =
      2 * (energy r * kernel p q * (w p*w q*w r).re)
    rw [← mul_add,e]; ring
  · ring
end XL.Square
end

/- Fourier -/
noncomputable section
namespace XL.Square
open Real Function Set
open scoped ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 1500000
abbrev CMap (m : ℕ) := E m →ₗ[ℝ] ℂ
def coord (m j : ℕ) : CMap m :=
  if h : j < m then Complex.ofRealCLM.toLinearMap.comp (EuclideanSpace.projₗ ⟨j,h⟩) else 0
def pair (m j : ℕ) : CMap m := coord m j + Complex.I • coord m (j+1)
def reflect {m : ℕ} (f : CMap m) := Complex.conjCLE.toLinearMap.comp f
/-- Kinetic coordinates of two representatives at height h, including both conjugates. -/
def row {m : ℕ} (h l : ℤ) (p : Wave) (left right : CMap m) : CMap m :=
    if p = (-l,h) then left else if p = (l,h) then right else
    if p = (l,-h) then reflect left else if p = (-l,-h) then reflect right else 0
def Xmap (p : Wave) : CMap 4 := √2 • row 1 1 p (pair 4 0) (pair 4 2)
def Ymap (n : ℤ) (p : Wave) : CMap 4 :=
  √(B n) • row (n-1) 1 p (-(reflect (pair 4 2))) (reflect (pair 4 0))
open Classical in
def Zmap (K : ℤ) (i : J) (p : Wave) : CMap (dims i) :=
  if _ : line i K p then
    √(shells K i) • (if i = 0 ∨ i = 1 then
       (if p.2 > 0 then pair _ 0 else reflect (pair _ 0))
     else row (if i = 2 then K-1 else K) K p (pair _ 0) (pair _ 2))
  else 0
theorem Zsupp (K : ℤ) (i : J) (p : Wave) (h : ¬line i K p) : Zmap K i p = 0 := by
  simp [Zmap,h]
theorem contT (K : ℤ) (a : Wave → ℂ) :
    Continuous (fun z => Tsum K (field a (Zmap K) z)) := by
  have hc (p : Wave) : Continuous (fun z => field a (Zmap K) z p) := by
    unfold field
    have cl (i : J) := (Zmap K i p).continuous_of_finiteDimensional
    fun_prop
  unfold Tsum
  apply continuous_finsetSum
  intro p _
  apply continuous_finsetSum
  intro q _
  by_cases h : -(p+q) ∈ grid K
  · simp only [h,↓reduceIte]; fun_prop
  · simp only [h,↓reduceIte]; exact continuous_const

def force (n : ℤ) : Wave := (0,n)
def pureH (K n : ℤ) (a : Wave → ℂ) :=
  ∑ p ∈ grid K, -(kernel p (force n - p) / (n:ℝ)) * (a p * a (force n - p)).re
def crossH {m : ℕ} (K n : ℤ) (a : Wave → ℂ) (F : Wave → CMap m) : E m →ₗ[ℝ] ℝ :=
  ∑ p ∈ grid K,
    let q := force n - p
    (-((kernel p q + kernel q p) / (n:ℝ))) •
      (Complex.reLm.comp ((a q) • F p))
def blockH (K n : ℤ) (a : Wave → ℂ) : Lin dims :=
  fun i => if i = 0 ∨ i = 1 then 0 else crossH K n a (Zmap K i)
theorem admH (K n : ℤ) (a : Wave → ℂ) : admissible (blockH K n a) := by
  intro i
  have hi := (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
  rcases hi with rfl|rfl|rfl|rfl <;> simp [dims,blockH] <;> rfl

/-- The selected-selected part of the symmetrized forcing convolution. -/
theorem mixed (n : ℤ) (x y : V) :
    -(1/2 - 1/B n) *
      ((Xmap (-1,1) x * (√(B n) • reflect (pair 4 0)) y).re -
       (Xmap (1,1) x * (√(B n) • (-reflect (pair 4 2))) y).re) =
      -D n * ⟪x,y⟫ := by
  simp [Xmap,row,pair,coord,reflect,Complex.mul_re,Complex.mul_im,
    PiLp.inner_apply,Fin.sum_univ_four,D]
  ring

def build {ι : Type} [Fintype ι] (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K)
    (ν I : ℝ) (hv : 0 < ν) (nodes : ι → ℝ) (a : (ι → ℝ) → Wave → ℂ) :
    Model dims (ι → ℝ) where
  A := 2
  B := B n
  d := shells K
  D := D n
  ν := ν
  order := order (hn.trans hk)
  pos := posD hn
  visc := hv
  rest := Model.spectral nodes
  c := fun r => 1/2 - ν*(n:ℝ)^2*I + pureH K n (a r)
  l := fun r => crossH K n (a r) Xmap
  m := fun r => crossH K n (a r) (Ymap n)
  L := fun r => blockH K n (a r)
  adm := fun r => admH _ _ _
  T := fun x y r z => (n:ℝ)^4*I - 2*ν*(n:ℝ)^6*I^2 +
    Tsum K (field (fun p => a r p + Xmap p x + Ymap n p y) (Zmap K) z)
  cont := fun _ _ _ => continuous_const.add (contT _ _)
  sep := by
    intro x y r z i u
    have h := separateSum (hn.trans hk) (fun p => a r p + Xmap p x + Ymap n p y)
      (Zmap K) (Zsupp K) z i u
    dsimp only at h
    linarith
end XL.Square
end

/- Galerkin -/
noncomputable section
namespace XL.Square
open Real Set MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
def upper (p : Wave) : Prop := 0 < p.2 ∨ (p.2 = 0 ∧ 0 < p.1)
def reserved (K n : ℤ) (p : Wave) : Prop :=
  p = force n ∨ ((p.1 = -1 ∨ p.1 = 1) ∧ (p.2 = 1 ∨ p.2 = n-1)) ∨
    ∃ i, line i K p
open Classical in
def others (K n : ℤ) := (grid K).filter (fun p => upper p ∧ ¬ reserved K n p)
abbrev Index (K n : ℤ) := Option (↥(others K n) × Bool)
abbrev Rest (K n : ℤ) := Index K n → ℝ
def nodes (K n : ℤ) : Index K n → ℝ
  | none => (n:ℝ)^2
  | some (p,_) => energy p.val
def upperCoeff (K n : ℤ) (I : ℝ) (r : Rest K n) (p : Wave) : ℂ :=
  if p = force n then (n:ℂ) * (-(I:ℂ) + Complex.I * r none)
  else if h : p ∈ others K n then
    (√(energy p) : ℂ) * ((r (some (⟨p,h⟩,false)) : ℂ) + Complex.I * r (some (⟨p,h⟩,true)))
  else 0
open Classical in
def background (K n : ℤ) (I : ℝ) (r : Rest K n) (p : Wave) : ℂ :=
  if upper p then upperCoeff K n I r p else conj (upperCoeff K n I r (-p))
def flow (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K) (ν I : ℝ) (hv : 0 < ν) :=
  build K n hn hk ν I hv (nodes K n) (background K n I)

/-- Square Galerkin in kinetic coordinates at fixed injection I, block maximum metric.
The three free moments are E-I², Z-n²I², P-n⁴I². -/
theorem quarticGalerkin (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K)
    (ν I : ℝ) (hv : 0 < ν) (x : State dims (Rest K n))
    (hx : (flow K n hn hk ν I hv).report x ∈ interior (range (flow K n hn hk ν I hv).report)) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal (c * δ^4) ≤ volume ((flow K n hn hk ν I hv).reachable x δ) :=
  (flow K n hn hk ν I hv).quartic
    (Model.finiteBlend _ (nodes K n) rfl) x hx

end XL.Square
end

/- Bridge -/
noncomputable section
namespace XL.Square
open Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
variable {K n : ℤ}

def picked (K n : ℤ) (x y : V) (z : Z dims) (p : Wave) :=
    Xmap p x + Ymap n p y + ∑ i, Zmap K i p (z i)
def XY (n : ℤ) (p : Wave) := (p.1 = -1 ∨ p.1 = 1) ∧
  (p.2 = 1 ∨ p.2 = -1 ∨ p.2 = n-1 ∨ p.2 = -(n-1))
def marked (K n : ℤ) (p : Wave) := XY n p ∨ ∃ i, line i K p
def four (n : ℤ) : Finset Wave := {(-1,1),(1,1),(1,n-1),(-1,n-1)}
theorem miss (x y : V) (z : Z dims) (p : Wave) (h : ¬marked K n p) :
    picked K n x y z p = 0 := by
  obtain ⟨px,py⟩ := p
  have hh (i : J) : Zmap K i (px,py) = 0 := Zsupp _ _ _ (fun hl => h (.inr ⟨i,hl⟩))
  have hx : ¬XY n (px,py) := fun hu => h (.inl hu)
  simp only [picked,hh,LinearMap.zero_apply,Finset.sum_const_zero,add_zero]
  simp only [XY] at hx
  simp only [Xmap,Ymap,row,Prod.mk.injEq]
  split_ifs <;> first | omega | simp

theorem fourOnly (hn : 3 ≤ n) (hk : n ≤ K) (p : Wave) (hp : marked K n p)
    (hq : marked K n (force n - p)) (hd : p.1 ≠ 0) : p ∈ four n := by
  obtain ⟨a,b⟩ := p
  simp only [marked,XY,line,force,Prod.fst_sub,Prod.snd_sub] at hp hq
  simp only [four,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  rcases hp with h|⟨i,h⟩ <;> rcases hq with g|⟨j,g⟩ <;> omega
theorem fits (hn : 3 ≤ n) (hk : n ≤ K) {p : Wave} (hp : marked K n p) :
    p ∈ grid K := by
  obtain ⟨a,b⟩ := p
  simp only [marked,XY,line] at hp
  simp [grid,Prod.ext_iff]
  rcases hp with h|⟨i,h⟩ <;> omega

theorem isolated (hn : 3 ≤ n) (hk : n ≤ K) (x y : V) (z : Z dims) :
    pureH K n (picked K n x y z) = -D n * ⟪x,y⟫ := by
  let w := picked K n x y z
  have sub : four n ⊆ grid K := by
    intro p hp
    apply fits hn hk
    left
    obtain ⟨a,b⟩ := p
    simp [four] at hp
    unfold XY; omega
  have S : pureH K n w =
      ∑ p ∈ four n, -(kernel p (force n - p) / (n:ℝ)) * (w p*w (force n-p)).re := by
    symm
    apply Finset.sum_subset sub
    intro p _ h
    by_cases h0 : p.1 = 0
    · have hdet : det p (force n-p) = 0 := by simp [det,force,h0]
      simp only [kernel,hdet,zero_div,neg_zero,zero_mul]
    by_cases hp : marked K n p
    · have hq : ¬marked K n (force n-p) := fun e => h (fourOnly hn hk p hp e h0)
      simp [w,miss x y z _ hq]
    · simp [w,miss x y z _ hp]
  have noZ (p : Wave) (hp : p.1 = -1 ∨ p.1 = 1) (i : J) : Zmap K i p = 0 := by
    apply Zsupp; unfold line; omega
  have a : w (-1,1) = Xmap (-1,1) x := by
    have H := noZ (-1,1) (Or.inl rfl)
    simp only [w,picked,H,LinearMap.zero_apply,Finset.sum_const_zero,add_zero,Ymap,row,Prod.mk.injEq]
    split_ifs <;> first | omega | simp
  have b : w (1,1) = Xmap (1,1) x := by
    have H := noZ (1,1) (Or.inr rfl)
    simp only [w,picked,H,LinearMap.zero_apply,Finset.sum_const_zero,add_zero,Ymap,row,Prod.mk.injEq]
    split_ifs <;> first | omega | simp
  have c : w (1,n-1) = (√(B n) • reflect (pair 4 0)) y := by
    have H := noZ (1,n-1) (Or.inr rfl)
    simp [w,picked,H,Xmap,Ymap,row,show n-1 ≠ 1 by omega,show n-1 ≠ -1 by omega]
  have d : w (-1,n-1) = (√(B n) • (-reflect (pair 4 2))) y := by
    have H := noZ (-1,n-1) (Or.inl rfl)
    simp [w,picked,H,Xmap,Ymap,row,show n-1 ≠ 1 by omega,show n-1 ≠ -1 by omega]
  have f1 : force n - (-1,1) = (1,n-1) := by ext <;> simp [force]
  have f2 : force n - (1,1) = (-1,n-1) := by ext <;> simp [force]
  have f3 : force n - (1,n-1) = (-1,1) := by rw [← f1,sub_sub_cancel]
  have f4 : force n - (-1,n-1) = (1,1) := by rw [← f2,sub_sub_cancel]
  have h1 : ((-1,1):Wave) ∉ ({(1,1),(1,n-1),(-1,n-1)}:Finset Wave) := by simp; omega
  have h2 : ((1,1):Wave) ∉ ({(1,n-1),(-1,n-1)}:Finset Wave) := by simp; omega
  have h3 : ((1,n-1):Wave) ≠ (-1,n-1) := by simp
  rw [← mixed,S,four,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_pair h3,
    f1,f2,f3,f4,mul_comm (w (1,n-1)),mul_comm (w (-1,n-1)),a,b,c,d]
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [kernel,energy,det,B,Int.cast_sub,Int.cast_neg,Int.cast_one]
  field_simp
  ring
end XL.Square
end

/- Convolution -/
noncomputable section
namespace XL.Square
open Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
variable {K n : ℤ}

def interact (K n : ℤ) (a w : Wave → ℂ) :=
  ∑ p ∈ grid K,
    let q := force n - p
    (-((kernel p q + kernel q p) / (n:ℝ))) * (a q * w p).re

theorem flipSum (n K : ℤ) (f : Wave → ℝ)
    (h : ∀ p, p ∉ grid K ∨ force n-p ∉ grid K → f p = 0) :
    ∑ p ∈ grid K, f p = ∑ p ∈ grid K, f (force n-p) := by
  let W := (grid K).filter (fun p => force n-p ∈ grid K)
  have cut : W ⊆ grid K := Finset.filter_subset _ _
  have g : ∀ p ∈ grid K, p ∉ W → force n-p ∉ grid K :=
    fun p hp hh e => hh (Finset.mem_filter.mpr ⟨hp,e⟩)
  rw [← Finset.sum_subset cut (f := f) (fun p hp he => h p (.inr (g p hp he))),
    ← Finset.sum_subset cut (f := fun p => f (force n-p)) (fun p hp he => h _ (.inl (g p hp he)))]
  have hs : ∀ p ∈ W, force n-p ∈ W := by
    intro p hp
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨v,by rw [sub_sub_cancel];exact u⟩
  exact Finset.sum_bij' (fun p _ => force n-p) (fun p _ => force n-p) hs hs
    (fun p _ => sub_sub_cancel _ _) (fun p _ => sub_sub_cancel _ _) (fun p _ => by rw [sub_sub_cancel])

theorem polarization (n K : ℤ) (a w : Wave → ℂ)
    (ha : ∀ p, p ∉ grid K → a p = 0) (hw : ∀ p, p ∉ grid K → w p = 0) :
    pureH K n (fun p => a p + w p) = pureH K n a + pureH K n w + interact K n a w := by
  let f := fun p => -(kernel p (force n-p)/(n:ℝ)) * (a p * w (force n-p)).re
  have he := flipSum n K f (by
    rintro p (hp|hp)
    · simp [f,ha p hp]
    · simp [f,hw _ hp])
  suffices hh : pureH K n (fun p => a p + w p) =
      pureH K n a + pureH K n w + interact K n a w + (∑ p ∈ grid K, f p) -
        ∑ p ∈ grid K, f (force n-p) by rw [hh,he,add_sub_cancel_right]
  simp only [pureH,interact,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [f,sub_sub_cancel,mul_add,add_mul,Complex.add_re,mul_comm (w p) (a _)]
  ring

theorem interactAdd (n K : ℤ) (a u v : Wave → ℂ) :
    interact K n a (fun p => u p + v p) = interact K n a u + interact K n a v := by
  simp only [interact,mul_add,Complex.add_re,Finset.sum_add_distrib]
theorem interactLin (n K : ℤ) (a : Wave → ℂ) {m : ℕ} (F : Wave → CMap m) (x : E m) :
    interact K n a (fun p => F p x) = crossH K n a F x := by
  simp only [interact,crossH,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
  rfl
theorem interactZ (K n : ℤ) (a : Wave → ℂ) (z : Z dims) :
    interact K n a (fun p => ∑ i, Zmap K i p (z i)) = zl (blockH K n a) z := by
  have h : interact K n a (fun p => ∑ i, Zmap K i p (z i)) =
      ∑ i, interact K n a (fun p => Zmap K i p (z i)) := by
    simp only [interact,Finset.mul_sum,Complex.re_sum]
    exact Finset.sum_comm
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0 ∨ i = 1
  · simp only [blockH,hi,↓reduceIte,LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p.1 = 0
    · simp [kernel,det,force,hp]
    · have hq : ¬line i K p := by rcases hi with rfl|rfl <;> norm_num [line,hp]
      simp [Zsupp K i p hq]
  · simp only [blockH,hi,↓reduceIte]; exact interactLin _ _ _ _ _

theorem padded (hn : 3 ≤ n) (hk : n ≤ K) (I : ℝ) (r : Rest K n)
    (p : Wave) (hp : p ∉ grid K) : background K n I r p = 0 := by
  have h (q : Wave) (hq : q ∉ grid K) : upperCoeff K n I r q = 0 := by
    classical
    have hu : q ≠ force n := by
      intro e
      apply hq
      rw [e]; simp [force,grid]; omega
    have ho : q ∉ others K n := fun e => hq (Finset.mem_filter.mp e).1
    simp [upperCoeff,hu,ho]
  unfold background
  split_ifs
  · exact h _ hp
  · rw [h,map_zero]
    obtain ⟨a,b⟩ := p
    simp [grid,Prod.ext_iff] at hp ⊢
    omega

theorem orderedInjection (hn : 3 ≤ n) (hk : n ≤ K) (ν I : ℝ) (hv : 0 < ν)
    (x y : V) (z : Z dims) (r : Rest K n) :
    let a := background K n I r
    let w := field (fun p => a p + Xmap p x + Ymap n p y) (Zmap K) z
    ((flow K n hn hk ν I hv).output (x,y,z,r)).1 = 1/2 - ν*(n:ℝ)^2*I + pureH K n w := by
  let a := background K n I r
  have hw : field (fun p => a p + Xmap p x + Ymap n p y) (Zmap K) z =
      fun p => a p + picked K n x y z p := by
    funext p
    simp only [field,picked,add_assoc]
  have hp : ∀ p, p ∉ grid K → picked K n x y z p = 0 :=
    fun p h => miss _ _ _ p (fun e => h (fits hn hk e))
  dsimp only
  rw [hw,polarization _ _ _ _ (padded hn hk I r) hp,isolated hn hk]
  unfold picked
  rw [interactAdd,interactAdd,interactLin,interactLin,interactZ]
  simp only [flow,build,Model.output,horizontal]
  ring

end XL.Square
end

/- CompactArea -/
noncomputable section
namespace XL.Model
open Real MeasureTheory Set
set_option maxHeartbeats 500000
variable {k : J → ℕ} {ι : Type} [Fintype ι]
local notation "S" => State k (ι → ℝ)
variable (M : Model k (ι → ℝ)) (nodes : ι → ℝ) (hr : M.rest = spectral nodes)
include hr
theorem control (x : S) : ‖x‖^2 ≤ M.mom 0 x := by
  let a := ∑ i, ‖x.2.2.1 i‖^2
  let b := ∑ i, ‖x.2.2.2 i‖^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have za : ‖x.2.2.1‖ ≤ √a := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg a)).mp
    rw [sq_sqrt ha]
    exact Finset.single_le_sum (f := fun j => ‖x.2.2.1 j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have zb : ‖x.2.2.2‖ ≤ √b := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg b)).mp
    rw [sq_sqrt hb]
    exact Finset.single_le_sum (f := fun j => ‖x.2.2.2 j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have z1 := (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr za
  have z2 := (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr zb
  rw [sq_sqrt ha] at z1
  rw [sq_sqrt hb] at z2
  have e : M.mom 0 x = ‖x.1‖^2 + ‖x.2.1‖^2 + a + b := by simp [mom,zm,hr,spectral,a,b]
  rw [e]
  refine ((sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg (‖x.1‖^2 + ‖x.2.1‖^2 + a + b))).mpr ?_).trans (by rw [sq_sqrt (by positivity)])
  simp only [Prod.norm_def,max_le_iff]
  refine ⟨?_,?_,?_,?_⟩ <;> apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp <;>
    rw [sq_sqrt (by positivity)] <;> linarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2.1‖]

theorem uniform (K : Set S) (hc : IsCompact K)
    (hi : ∀ x ∈ K, M.report x ∈ interior (range M.report)) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ x ∈ K, M.Lower x c δ₀ := by
  let f := fun (p : S × ℝ) (j : Fin 3) => M.report p.1 j - p.2^2*M.reserve j.val
  have cf : Continuous f := by unfold f report mom zm; rw [hr]; unfold spectral; fun_prop
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' interior (range M.report) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = 0 at ht
    subst t
    change f (x,0) ∈ interior (range M.report)
    rw [show f (x,0) = M.report x by ext; simp [f]]
    exact hi x hx
  obtain ⟨U,W,_,ho,hU,hW,hw⟩ := generalized_tube_lemma hc isCompact_singleton
    (isOpen_interior.preimage cf) hsub
  obtain ⟨ε,hε,he'⟩ := Metric.isOpen_iff.mp ho 0 (hW (mem_singleton _))
  let e := ε/2
  have he : 0 < e := half_pos hε
  have ew : e ∈ W := he' (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]; unfold e; linarith)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn
    (f := fun x => f (x,e) 0) (by exact ((continuous_apply 0).comp (cf.comp (continuous_id.prodMk (continuous_const (y := e))))).continuousOn)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := fun x => x) continuous_id.continuousOn
  let C := |A| + √|D|
  let L := e*M.pace + C
  have hL : 0 < L := by
    have := lt_of_lt_of_le zero_lt_one M.pace_one
    unfold L C; positivity
  refine ⟨4*M.ν*M.D*spread M.d*(e/L)^4,L,?_,hL,fun x hx δ hδ hsmall => ?_⟩
  · have := M.visc; have := M.pos; have := spread_pos M.order; positivity
  obtain ⟨y,hy⟩ := interior_subset (show f (x,e) ∈ interior (range M.report) from hw ⟨hU hx,ew⟩)
  have hxy : ‖x‖+‖y‖ ≤ C := by
    refine add_le_add ((hA x hx).trans (le_abs_self A)) ?_
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (abs_nonneg _)]
    have hy' : M.mom 0 y = f (x,e) 0 := congrFun hy 0
    have hd := hD x hx
    rw [Real.norm_eq_abs] at hd
    refine (M.control nodes hr y).trans ?_
    rw [hy']
    exact (le_abs_self _).trans (hd.trans (le_abs_self _))
  let s := δ/L
  have hs : 0 < s := by unfold s; positivity
  have ht := (div_le_one hL).mpr hsmall
  obtain ⟨X,hX,dX⟩ := blend x.1 y.1 hs.le ht
  obtain ⟨Y,hY,dY⟩ := blend x.2.1 y.2.1 hs.le ht
  obtain ⟨z,hz,dz⟩ := blendPi x.2.2.1 y.2.2.1 hs.le ht
  obtain ⟨a,ha,da⟩ := blendPi x.2.2.2 y.2.2.2 hs.le ht
  have hd : dist (X,Y,z,a) x ≤ s*C := by
    simp only [Prod.dist_eq,max_le_iff]
    simp only [Prod.norm_def] at hxy
    refine ⟨dX.trans ?_,dY.trans ?_,dz.trans ?_,da.trans ?_⟩ <;>
      apply mul_le_mul_of_nonneg_left _ hs.le <;> refine le_trans (add_le_add ?_ ?_) hxy <;>
      first | exact le_max_left _ _ | exact le_max_of_le_right (le_max_left _ _) |
        exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _)) |
        exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  rw [show 4*M.ν*M.D*spread M.d*(e/L)^4*δ^4 = 4*M.ν*M.D*spread M.d*(s*e)^4 by unfold s; ring]
  apply M.areaOfRoom x (X,Y,z,a) δ (s*e) (by positivity)
  · intro j hj
    have ez : zm M.d j z = (1-s^2)*zm M.d j x.2.2.1 + s^2*zm M.d j y.2.2.1 := by
      unfold zm
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hz]; ring
    have ea : M.rest j a = (1-s^2)*M.rest j x.2.2.2 + s^2*M.rest j y.2.2.2 := by
      rw [hr]; unfold spectral
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ha]; ring
    have ey : M.mom j y = M.mom j x - e^2*M.reserve j := congrFun hy ⟨j,by omega⟩
    simp only [mom,hX,hY,ez,ea] at ey ⊢
    linarith [congrArg (fun u => s^2*u) ey]
  · calc
      _ ≤ s*e*M.pace+s*C := by linarith
      _ = s*L := by unfold L; ring
      _ = δ := div_mul_cancel₀ _ hL.ne'
end XL.Model
end

/- Orders -/
noncomputable section
namespace XL
open Real Set
set_option maxHeartbeats 800000
variable {S : Type} [MetricSpace S] {E : Type} [NormedAddCommGroup E]
def G (x : S) (d : ℕ) (f : S → E) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ y, dist y x ≤ δ → ‖f y‖ ≤ C * δ^d
namespace G
variable {x : S} {d e : ℕ} {f g : S → E}
theorem small (h : ∀ y, ‖f y‖ ≤ dist y x) : G x 1 f :=
  ⟨1,by norm_num,fun δ _ _ y hy => by simpa using (h y).trans hy⟩
theorem zero : G x d (fun _ => (0:E)) := ⟨0,le_rfl,by simp⟩
theorem const (a : E) : G x 0 (fun _ => a) := ⟨‖a‖,norm_nonneg _,by simp⟩
theorem add (h : G x d f) (k : G x d g) : G x d (fun y => f y + g y) := by
  obtain ⟨a,ha,u⟩ := h
  obtain ⟨b,hb,v⟩ := k
  refine ⟨a+b,by positivity,fun δ hδ h1 y hy => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (u δ hδ h1 y hy) (v δ hδ h1 y hy))
theorem weaken (h : G x d f) (he : e ≤ d) : G x e f := by
  obtain ⟨a,ha,u⟩ := h
  exact ⟨a,ha,fun δ hδ h1 y hy => (u δ hδ h1 y hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le h1 he) ha)⟩
theorem bound {B : Type} [NormedAddCommGroup B] {q : S → B}
    (h : G x d f) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ y, ‖q y‖ ≤ c * ‖f y‖) : G x d q := by
  obtain ⟨a,ha,u⟩ := h
  refine ⟨c*a,by positivity,fun δ hδ h1 y hy => ?_⟩
  rw [mul_assoc]; exact (hle y).trans (mul_le_mul_of_nonneg_left (u δ hδ h1 y hy) hc)
theorem lin [NormedSpace ℝ E] [FiniteDimensional ℝ E] (h : G x d f)
    (L : E →ₗ[ℝ] ℂ) : G x d (fun y => L (f y)) :=
  h.bound (norm_nonneg (LinearMap.toContinuousLinearMap L))
    (fun _ => (LinearMap.toContinuousLinearMap L).le_opNorm _)
theorem prod {B C : Type} [NormedAddCommGroup B] [NormedAddCommGroup C]
    {p : S → B} {q : S → C} (h : G x d f) (k : G x e p)
    (hle : ∀ y, ‖q y‖ ≤ ‖f y‖ * ‖p y‖) : G x (d+e) q := by
  obtain ⟨a,ha,u⟩ := h
  obtain ⟨b,hb,v⟩ := k
  refine ⟨a*b,by positivity,fun δ hδ h1 y hy => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact (hle y).trans (mul_le_mul (u δ hδ h1 y hy) (v δ hδ h1 y hy) (norm_nonneg _) (by positivity))
theorem mul {B : Type} [NormedRing B] {p q : S → B}
    (h : G x d p) (k : G x e q) : G x (d+e) (fun y => p y * q y) :=
  h.prod k (fun _ => norm_mul_le _ _)
theorem scale {B : Type} [NormedRing B] {p : S → B} (h : G x d p)
    (a : B) : G x d (fun y => a * p y) :=
  h.bound (norm_nonneg a) (fun _ => norm_mul_le _ _)
theorem re {p : S → ℂ} (h : G x d p) : G x d (fun y => (p y).re) :=
  h.bound (by norm_num : (0:ℝ) ≤ 1) (fun _ => by rw [Real.norm_eq_abs,one_mul]; exact Complex.abs_re_le_norm _)
theorem sq (h : G x 1 f) : G x 2 (fun y => ‖f y‖^2) :=
  h.prod h (fun y => by rw [Real.norm_of_nonneg (sq_nonneg _),pow_two])
theorem sum {ι : Type} (s : Finset ι) (p : ι → S → E) (h : ∀ i ∈ s, G x d (p i)) :
    G x d (fun y => ∑ i ∈ s, p i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (x := x) (d := d) (E := E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))
end G
end XL
end

/- Shear -/
noncomputable section
namespace XL.Square
open Real Set
open scoped ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 1300000
abbrev Space (K n : ℤ) := State dims (Rest K n)
variable {K n : ℤ} {x : Space K n}
structure Shear (x : Space K n) : Prop where
  X : x.1 = 0
  Y : x.2.1 = 0
  Z : ∀ i, ¬(i = 0 ∨ i = 1) → x.2.2.1 i = 0
  A : ∀ p : Wave, p.1 ≠ 0 → background K n 0 x.2.2.2 p = 0
  R : ∀ i, nodes K n i ≠ 9 → x.2.2.2 i = 0

def bg (p : Wave) (y : Space K n) := background K n 0 y.2.2.2 p
theorem bgLin (K n : ℤ) (p : Wave) : ∃ L : Space K n →ₗ[ℝ] ℂ, ∀ y, L y = bg p y := by
  refine ⟨{ toFun := bg p, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a b
    simp only [bg,background,upperCoeff]
    split_ifs <;> simp [map_add] <;> ring
  · intro t a
    simp only [bg,background,upperCoeff]
    split_ifs <;> simp [Complex.real_smul] <;> ring

theorem bSmall (h : Shear x) (p : Wave) (hp : p.1 ≠ 0) : G x 1 (bg p) := by
  obtain ⟨L,hl⟩ := bgLin K n p
  have he : bg p = fun y => L (y-x) := by
    funext y
    rw [map_sub,hl,hl,show bg p x = 0 from h.A p hp,sub_zero]
  rw [he]
  exact (G.small (f := fun y => y-x) (fun y => by rw [dist_eq_norm])).lin L

theorem boundedLin {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (x : B) (L : B →ₗ[ℝ] ℂ) : G x 0 (fun y => L y) := by
  have hh : G x 0 (fun y => y) := by
    refine ⟨1+‖x‖,by positivity,fun δ _ hd y hy => ?_⟩
    rw [pow_zero,mul_one]
    rw [dist_eq_norm] at hy
    exact (norm_le_norm_sub_add y x).trans (by linarith)
  exact hh.lin L

theorem bBound (x : Space K n) (p : Wave) : G x 0 (bg p) := by
  obtain ⟨L,hl⟩ := bgLin K n p
  rw [← funext hl]
  exact boundedLin x L

theorem xSmall (h : Shear x) : G x 1 (fun y => y.1) := by
  apply G.small
  intro y
  rw [Prod.dist_eq,h.X,dist_zero_right]; exact le_max_left _ _
theorem ySmall (h : Shear x) : G x 1 (fun y => y.2.1) := by
  apply G.small
  intro y
  rw [Prod.dist_eq,Prod.dist_eq,h.Y,dist_zero_right]
  exact le_max_of_le_right (le_max_left _ _)
theorem zDist (x y : Space K n) (i : J) : dist (y.2.2.1 i) (x.2.2.1 i) ≤ dist y x := by
  rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (dist_le_pi_dist _ _ i)))
theorem zSmall (h : Shear x) (i : J) (hi : ¬(i = 0 ∨ i = 1)) :
    G x 1 (fun y => y.2.2.1 i) := by
  apply G.small
  intro y
  simpa only [h.Z i hi,dist_zero_right] using zDist x y i
theorem zBound (x : Space K n) (i : J) : G x 0 (fun y => y.2.2.1 i) := by
  refine ⟨1+‖x.2.2.1 i‖,by positivity,fun δ _ hd y hy => ?_⟩
  have hh := (zDist x y i).trans (hy.trans hd)
  rw [dist_eq_norm] at hh
  rw [pow_zero,mul_one]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hh _)
def wave (p : Wave) (y : Space K n) :=
  field (fun q => bg q y + Xmap q y.1 + Ymap n q y.2.1) (Zmap K) y.2.2.1 p
theorem wSmall (h : Shear x) (p : Wave) (hp : p.1 ≠ 0) : G x 1 (wave p) := by
  unfold wave field
  refine (((bSmall h p hp).add ((xSmall h).lin _)).add ((ySmall h).lin _)).add ?_
  refine G.sum (x := x) _ (fun i (y : Space K n) => Zmap K i p (y.2.2.1 i)) ?_
  intro i _
  by_cases hi : i = 0 ∨ i = 1
  · have hh : ¬line i K p := by
      rcases hi with rfl|rfl <;> norm_num [line,hp]
    rw [Zsupp K i p hh]
    exact G.zero
  · exact (zSmall h i hi).lin _
theorem wBound (h : Shear x) (p : Wave) : G x 0 (wave p) := by
  unfold wave field
  refine (((bBound x p).add (((xSmall h).lin _).weaken (by decide))).add
    (((ySmall h).lin _).weaken (by decide))).add ?_
  exact G.sum (x := x) _ (fun i (y : Space K n) => Zmap K i p (y.2.2.1 i)) (fun i _ => (zBound x i).lin _)
theorem Tsmall (h : Shear x) : G x 2 (fun y => Tsum K (fun p => wave p y)) := by
  unfold Tsum
  refine G.sum (x := x) _ (fun p (y : Space K n) => ∑ q ∈ grid K, if -(p+q) ∈ grid K then
    energy (-(p+q)) * kernel p q * (wave p y*wave q y*wave (-(p+q)) y).re else 0) ?_
  intro p _
  refine G.sum (x := x) _ (fun q (y : Space K n) => if -(p+q) ∈ grid K then
    energy (-(p+q)) * kernel p q * (wave p y*wave q y*wave (-(p+q)) y).re else 0) ?_
  intro q _
  by_cases hr : -(p+q) ∈ grid K
  · simp only [hr,↓reduceIte]
    by_cases hd : det p q = 0
    · simp only [kernel,hd,zero_div,mul_zero,zero_mul]; exact G.zero
    have hn : ¬(p.1 = 0 ∧ q.1 = 0) := fun ⟨a,b⟩ => hd (by simp [det,a,b])
    by_cases hp : p.1 = 0
    · exact (((wBound h p).mul (wSmall h q (fun e => hn ⟨hp,e⟩))).mul
        (wSmall h (-(p+q)) (by simp only [Prod.fst_neg,Prod.fst_add]; omega))).re.scale _
    by_cases hq : q.1 = 0
    · exact (((wSmall h p hp).mul (wBound h q)).mul
        (wSmall h (-(p+q)) (by simp only [Prod.fst_neg,Prod.fst_add]; omega))).re.scale _
    exact (((wSmall h p hp).mul (wSmall h q hq)).mul (wBound h _)).re.scale _
  · simp only [hr,↓reduceIte]; exact G.zero
end XL.Square
end

/- Transfer -/
noncomputable section
namespace XL.Square
open Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 900000
variable {K n : ℤ} {x : Space K n}
theorem pureSmall (h : Shear x) : G x 2 (fun y => pureH K n (background K n 0 y.2.2.2)) := by
  unfold pureH
  refine G.sum (x := x) _ (fun p (y : Space K n) => -(kernel p (force n - p) / (n:ℝ)) *
    (bg p y * bg (force n - p) y).re) ?_
  intro p _
  by_cases hp : p.1 = 0
  · have eq : det p (force n - p) = 0 := by simp [det,force,hp]
    simp only [kernel,eq,zero_div,neg_zero,zero_mul]; exact G.zero
  exact ((bSmall h p hp).mul (bSmall h (force n - p) (by simp [force,hp]))).re.scale _

theorem crossSmall (h : Shear x) {m : ℕ} (F : Wave → CMap m)
    {f : Space K n → E m} (hf : G x 1 f) :
    G x 2 (fun y => crossH K n (background K n 0 y.2.2.2) F (f y)) := by
  simp only [crossH,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
  refine G.sum (x := x) _ (fun p (y : Space K n) => -((kernel p (force n-p)+kernel (force n-p) p)/(n:ℝ)) *
    (bg (force n-p) y * F p (f y)).re) ?_
  intro p _
  by_cases hp : p.1 = 0
  · have eq : det p (force n - p) = 0 := by simp [det,force,hp]
    have eq' : det (force n - p) p = 0 := by simp [det,force,hp]
    simp only [kernel,eq,eq',zero_div,neg_zero,add_zero,zero_mul]; exact G.zero
  exact ((bSmall h (force n-p) (by simp [force,hp])).mul (hf.lin (F p))).re.scale _

def inj (y : Space K n) : ℝ :=
  let a := background K n 0 y.2.2.2
  pureH K n a + (crossH K n a Xmap y.1 + crossH K n a (Ymap n) y.2.1 +
    (-D n) * ⟪y.1,y.2.1⟫) + zl (blockH K n a) y.2.2.1
theorem injSmall (h : Shear x) : G x 2 inj := by
  have hh : G x 2 (fun y => ⟪y.1,y.2.1⟫) :=
    (xSmall h).prod (ySmall h) fun y => by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
  refine ((pureSmall h).add (((crossSmall h Xmap (xSmall h)).add
    (crossSmall h (Ymap n) (ySmall h))).add (hh.scale _))).add ?_
  unfold zl
  refine G.sum (x := x) _ (fun i (y : Space K n) => blockH K n (background K n 0 y.2.2.2) i (y.2.2.1 i)) ?_
  intro i _
  by_cases hi : i = 0 ∨ i = 1
  · simp only [blockH,hi,↓reduceIte,LinearMap.zero_apply]; exact G.zero
  simp only [blockH,hi,↓reduceIte]
  exact crossSmall h _ (zSmall h i hi)

def g (d : ℝ) := d^3 - 14*d^2 + 49*d - 36
def excess (y : Space K n) : ℝ :=
    g 2 * ‖y.1‖^2 + g (B n) * ‖y.2.1‖^2 +
    (∑ i, g (shells K i) * ‖y.2.2.1 i‖^2) +
    ∑ i, g (nodes K n i) * ‖y.2.2.2 i‖^2
theorem excessSmall (h : Shear x) : G x 2 excess := by
  refine ((((xSmall h).sq.scale _).add ((ySmall h).sq.scale _)).add ?_).add ?_
  · refine G.sum (x := x) _ (fun i (y : Space K n) => g (shells K i) * ‖y.2.2.1 i‖^2) ?_
    intro i _
    by_cases hi : i = 0 ∨ i = 1
    · have eq : g (shells K i) = 0 := by rcases hi with rfl|rfl <;> norm_num [shells,g]
      simp only [eq,zero_mul]; exact G.zero
    exact (zSmall h i hi).sq.scale _
  · refine G.sum (x := x) _ (fun i (y : Space K n) => g (nodes K n i) * ‖y.2.2.2 i‖^2) ?_
    intro i _
    by_cases hi : nodes K n i = 9
    · have eq : g (nodes K n i) = 0 := by rw [hi]; norm_num [g]
      simp only [eq,zero_mul]; exact G.zero
    have hh : G x 1 (fun y => y.2.2.2 i) := by
      apply G.small
      intro y
      have hh := dist_le_pi_dist y.2.2.2 x.2.2.2 i
      rw [h.R i hi,dist_zero_right] at hh
      rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right hh))
    exact hh.sq.scale _
end XL.Square
end

/- Upper -/
noncomputable section
namespace XL.Square
open Real Set MeasureTheory
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
variable {K n : ℤ} {x : Space K n}
theorem excessId (hn : 3 ≤ n) (hk : n ≤ K) {ν : ℝ} (hv : 0 < ν)
    (y : Space K n) :
    let M := flow K n hn hk ν 0 hv
    excess y = M.mom 3 y - 14*M.mom 2 y + 49*M.mom 1 y - 36*M.mom 0 y := by
  have aux {ι : Type} [Fintype ι] (w : ι → ℝ) (u : ι → ℝ) :
      ∑ i, g (w i) * u i = (∑ i, w i ^ 3 * u i) - 14*(∑ i, w i ^ 2 * u i) +
        49*(∑ i, w i ^ 1 * u i) - 36*(∑ i, w i ^ 0 * u i) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold g; ring
  simp only [excess,Model.mom,flow,build,zm,Model.spectral]
  rw [aux (shells K) (fun i => ‖y.2.2.1 i‖^2),aux (nodes K n) (fun i => ‖y.2.2.2 i‖^2)]
  unfold g
  ring

def centered (ν : ℝ) (y : Space K n) :=
    Tsum K (fun p => wave p y) + (-2*ν) * excess y

theorem shearUpper (hn : 3 ≤ n) (hk : n ≤ K) {ν : ℝ} (hv : 0 < ν) (h : Shear x) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      volume ((flow K n hn hk ν 0 hv).reachable x δ) ≤ ENNReal.ofReal (C * δ^4) := by
  let M := flow K n hn hk ν 0 hv
  obtain ⟨a,ha,ha'⟩ := injSmall h
  have cp : G x 2 (centered ν) := (Tsmall h).add ((excessSmall h).scale _)
  obtain ⟨b,hb,hb'⟩ := cp
  let c := -2*ν*(14*M.mom 2 x - 49*M.mom 1 x + 36*M.mom 0 x)
  refine ⟨4*a*b+1,by positivity,fun δ hδ h1 => ?_⟩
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
  refine (measure_mono incl).trans ?_
  unfold U W
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [show 0 ≤ a*δ^2 by positivity])]
  exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ δ^4 by positivity])
end XL.Square
end

/- Sharp -/
noncomputable section
namespace XL.Square
open Real Set MeasureTheory
set_option maxHeartbeats 1300000
variable {K n : ℤ}

def lone (i : Index K n) (t : ℝ) : Rest K n := fun j => if j = i then t else 0
theorem ninth (hn : 3 ≤ n) (hk : n ≤ K) :
    ∃ i : Index K n, nodes K n i = 9 ∧ ∀ t : ℝ, ∀ p : Wave, p.1 ≠ 0 →
      background K n 0 (lone i t) p = 0 := by
  classical
  obtain ⟨i,hi,hu⟩ : ∃ i : Index K n, nodes K n i = 9 ∧
      ∀ p : ↥(others K n), p.val.1 ≠ 0 → ∀ b : Bool, some (p,b) ≠ i := by
    by_cases h : n = 3
    · subst n
      exact ⟨none,by norm_num [nodes],by simp⟩
    have mem : ((0,3) : Wave) ∈ others K n := by
      rw [others,Finset.mem_filter]
      refine ⟨?_,by norm_num [upper],?_⟩
      · simp [grid]; omega
      · simp [reserved,force,line,show (0:ℤ) ≠ K by omega,show (0:ℤ) ≠ -K by omega]; omega
    let q : ↥(others K n) := ⟨(0,3),mem⟩
    refine ⟨some (q,true),by norm_num [nodes,q,energy],?_⟩
    intro p hp b he
    have e : p = q := congrArg Prod.fst (Option.some.inj he)
    exact hp (by rw [e])
  refine ⟨i,hi,fun t p hp => ?_⟩
  have hh (q : Wave) (hq : q.1 ≠ 0) : upperCoeff K n 0 (lone i t) q = 0 := by
    have ne : q ≠ force n := fun e => hq (by rw [e]; rfl)
    unfold upperCoeff
    split_ifs with h h'
    · contradiction
    · simp [lone,hu ⟨q,h'⟩ hq]
    · rfl
  unfold background
  split_ifs
  · exact hh _ hp
  · rw [hh _ (by simp [hp]), map_zero]

abbrev Rep := Fin 3 → ℝ
def wa (v : Rep) := (36*v 0-13*v 1+v 2)/24
def wb (v : Rep) := (10*v 1-9*v 0-v 2)/15
def wc (v : Rep) := (4*v 0-5*v 1+v 2)/40
def ok := {v : Rep | 0 < wa v ∧ 0 < wb v ∧ 0 < wc v}
def r₀ : Rep := ![3,14,98]
theorem openOK : IsOpen ok := by
  have ha : Continuous wa := by unfold wa; fun_prop
  have hb : Continuous wb := by unfold wb; fun_prop
  have hc : Continuous wc := by unfold wc; fun_prop
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) ha).inter ((isOpen_lt (continuous_const (y := (0:ℝ))) hb).inter
    (isOpen_lt (continuous_const (y := (0:ℝ))) hc))

def pack (w : Z dims) (i : Index K n) (v : Rep) : Space K n :=
  (0,0,(fun j => (if j = 0 then √(wa v) else if j = 1 then √(wb v) else 0) • w j),
    lone i (√(wc v)))
theorem packReport (hn : 3 ≤ n) (hk : n ≤ K) {ν : ℝ} (hv : 0 < ν)
    (w : Z dims) (hw : ∀ i, ‖w i‖ = 1) (i : Index K n) (hi : nodes K n i = 9)
    (v : Rep) (h : v ∈ ok) :
    (flow K n hn hk ν 0 hv).report (pack w i v) = v := by
  rcases h with ⟨ha,hb,hc⟩
  funext j
  have spec : Model.spectral (nodes K n) j.val (lone i (√(wc v))) =
      9^j.val * wc v := by
    unfold Model.spectral
    rw [Finset.sum_eq_single i]
    · simp [lone,hi,Real.sq_sqrt hc.le]
    · intro k _ hki; simp [lone,hki]
    · simp
  simp only [Model.report,Model.mom,pack,flow,build,spec,zm,Fin.sum_univ_four]
  simp [shells,norm_smul,hw,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  have hj := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j
  rcases hj with rfl|rfl|rfl <;> norm_num [wa,wb,wc] <;> ring

theorem interiorShear (hn : 3 ≤ n) (hk : n ≤ K) {ν : ℝ} (hv : 0 < ν) :
    ∃ x : Space K n, Shear x ∧ (flow K n hn hk ν 0 hv).report x ∈
      interior (range (flow K n hn hk ν 0 hv).report) := by
  obtain ⟨i,hi,ha⟩ := ninth hn hk
  obtain ⟨w,hw⟩ := dirs (admH K n 0) 0
  have hp := packReport hn hk hv w (fun j => (hw j).1) i hi
  refine ⟨pack w i r₀,⟨rfl,rfl,?_,ha _,?_⟩,?_⟩
  · intro j hj
    simp [pack, (not_or.mp hj).1, (not_or.mp hj).2]
  · intro j hj
    simp [pack,lone,show j ≠ i from fun e => hj (e ▸ hi)]
  · have h0 : r₀ ∈ ok := by norm_num [ok,r₀,wa,wb,wc]
    rw [hp r₀ h0]
    exact mem_interior.mpr ⟨ok,fun v hv' => ⟨_,hp v hv'⟩,openOK,h0⟩

theorem sharpGalerkin (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K)
    (ν : ℝ) (hv : 0 < ν) :
    let M := flow K n hn hk ν 0 hv
    ∃ x : Space K n, M.report x ∈ interior (range M.report) ∧
      ∃ c C δ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ENNReal.ofReal (c*δ^4) ≤ volume (M.reachable x δ) ∧
        volume (M.reachable x δ) ≤ ENNReal.ofReal (C*δ^4) := by
  obtain ⟨x,h,hi⟩ := interiorShear hn hk hv
  obtain ⟨c,d,hc,hd,lo⟩ := quarticGalerkin K n hn hk ν 0 hv x hi
  obtain ⟨C,hC,up⟩ := shearUpper hn hk hv h
  exact ⟨x,hi,c,C,min d 1,hc,hC,lt_min hd zero_lt_one,fun δ hp hs =>
    ⟨lo δ hp (le_min_iff.mp hs).1,up δ hp (le_min_iff.mp hs).2⟩⟩

theorem uniformGalerkin (K n : ℤ) (hn : 3 ≤ n) (hk : n ≤ K)
    (ν I : ℝ) (hv : 0 < ν) (A : Set (Space K n)) (hc : IsCompact A)
    (hi : ∀ x ∈ A, (flow K n hn hk ν I hv).report x ∈
      interior (range (flow K n hn hk ν I hv).report)) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ x ∈ A, (flow K n hn hk ν I hv).Lower x c δ₀ :=
  Model.uniform _ (nodes K n) rfl A hc hi


end XL.Square
end

/- Infinite -/
noncomputable section
namespace XL
open Real Set MeasureTheory
set_option maxHeartbeats 1000000
abbrev Seq (ι : Type) := lp (fun _ : ι => ℝ) 2
variable {ι : Type} {k : J → ℕ}
def spectralSeries (c : ℕ → ι → ℝ) (j : ℕ) (x : Seq ι) := ∑' i, c j i * ‖x i‖^2
def ValidWeights (c : ℕ → ι → ℝ) := ∀ j : ℕ, j ≤ 3 → ∀ i, c j i ∈ Icc (0:ℝ) 1
theorem seqSum (x : Seq ι) : HasSum (fun i => ‖x i‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x
theorem weightedSum {c : ℕ → ι → ℝ} (hc : ValidWeights c) (x : Seq ι)
    (j : ℕ) (hj : j ≤ 3) : HasSum (fun i => c j i * ‖x i‖^2) (spectralSeries c j x) := by
  exact (Summable.of_nonneg_of_le (fun i => mul_nonneg (hc j hj i).1 (sq_nonneg _))
    (fun i => mul_le_of_le_one_left (sq_nonneg _) (hc j hj i).2) (seqSum x).summable).hasSum

theorem seqBlend (M : Model k (Seq ι)) (c : ℕ → ι → ℝ) (hc : ValidWeights c)
    (hs : M.rest = spectralSeries c) : M.Blendable := by
  intro a b
  let d : Seq ι := ⟨_, a.memℓp.norm.add b.memℓp.norm⟩
  refine ⟨‖d‖,norm_nonneg _,fun s h1 h2 => ?_⟩
  choose v hv hd using fun i => blend (a i) (b i) h1 h2
  have he (i : ι) : ‖v i - a i‖ ≤ (s • d) i := by
    change ‖v i - a i‖ ≤ s * (‖a i‖ + ‖b i‖)
    simpa only [dist_eq_norm] using hd i
  have hm : Memℓp (fun i => v i-a i) 2 := (s • d).memℓp.mono he
  have hmv : Memℓp v 2 := by
    have hv' := hm.add a.memℓp
    rwa [show (fun i => v i - a i) + (fun i => a i) = v by funext i; simp] at hv'
  let u : Seq ι := ⟨v,hmv⟩
  refine ⟨u,?_,fun j hj => ?_⟩
  · rw [dist_eq_norm]
    have hle : ‖u-a‖ ≤ ‖s • d‖ :=
      lp.norm_mono (by norm_num) fun i => (he i).trans (le_abs_self _)
    rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg h1] at hle
  rw [hs]
  have h := ((weightedSum hc a j (by omega)).mul_left (1-s^2)).add
    ((weightedSum hc b j (by omega)).mul_left (s^2))
  refine HasSum.tsum_eq (h.congr_fun ?_)
  intro i
  change c j i * ‖v i‖^2 = (1-s^2)*(c j i*‖a i‖^2)+s^2*(c j i*‖b i‖^2)
  rw [hv]; ring

theorem quarticInfinite (M : Model k (Seq ι)) (c : ℕ → ι → ℝ) (hc : ValidWeights c)
    (hs : M.rest = spectralSeries c) (x : State k (Seq ι))
    (hx : M.report x ∈ interior (range M.report)) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ M.Lower x C δ₀ :=
  M.quartic (seqBlend M c hc hs) x hx

end XL
end

/- Sobolev -/
noncomputable section
namespace XL.PDE
open Square Real Set MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
def height (n : ℤ) (i : J) : ℤ := n + (i.val:ℤ) + 1
def shell (n : ℤ) (i : J) := (height n i : ℝ)^2
def sizes : J → ℕ := fun _ => 2
theorem increasing {n : ℤ} (hn : 3 ≤ n) : Ordered (shell n) := by
  have hh : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold Ordered
  norm_num [shell,height]
  constructor
  · nlinarith
  · constructor <;> nlinarith
def special (n : ℤ) (p : Wave) :=
  p = force n ∨ ((p.1 = -1 ∨ p.1 = 1) ∧ (p.2 = 1 ∨ p.2 = n-1)) ∨
    (p.1 = 0 ∧ ∃ i, p.2 = height n i)
abbrev Other (n : ℤ) := {p : Wave // Square.upper p ∧ ¬ special n p}
abbrev Idx (n : ℤ) := Option (Other n × Bool)
abbrev Tail (n : ℤ) := Seq (Idx n)
def node (n : ℤ) : Idx n → ℝ
  | none => (n:ℝ)^2
  | some (p,_) => energy p.val
def weights (n : ℤ) (m j : ℕ) (i : Idx n) := node n i ^ j / (1 + node n i)^(m+1)
theorem valid (n : ℤ) {m : ℕ} (hm : 12 ≤ m) : ValidWeights (weights n m) := by
  intro j hj i
  have hp : 0 ≤ node n i := by
    cases i with
    | none => exact sq_nonneg _
    | some a => simp only [node,energy]; positivity
  unfold weights
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact (pow_le_pow_left₀ hp (show node n i ≤ 1 + node n i by linarith) j).trans
    (pow_le_pow_right₀ (by linarith) (by omega))
open Classical in
def posCoeff (n : ℤ) (m : ℕ) (I : ℝ) (r : Tail n) (p : Wave) : ℂ :=
  if p = force n then (n:ℂ) * (-(I:ℂ) + Complex.I * (√(weights n m 0 none) * r none : ℝ))
  else if h : Square.upper p ∧ ¬special n p then
    (√(energy p/(1 + energy p)^(m+1)) : ℂ) *
      ((r (some (⟨p,h⟩,false)) : ℂ) + Complex.I * r (some (⟨p,h⟩,true)))
  else 0
open Classical in
def bg (n : ℤ) (m : ℕ) (I : ℝ) (r : Tail n) (p : Wave) : ℂ :=
  if Square.upper p then posCoeff n m I r p else conj (posCoeff n m I r (-p))

def rawH (n : ℤ) (a : Wave → ℂ) : ℝ := ∑' p : Wave,
  -(kernel p (force n - p) / (n:ℝ)) * (a p * a (force n - p)).re
def rawT (a : Wave → ℂ) : ℝ := ∑' pq : Wave × Wave,
  let p := pq.1
  let q := pq.2
  let r := -(p+q)
  energy r * kernel p q * (a p*a q*a r).re
/-- Group the three placements of a single vertical coefficient.
No two vertical coefficients can occur in a non-collinear closed triad. -/
def derivative (a : Wave → ℂ) (p : Wave) : ℂ := ∑' q : Wave,
  let r := -(p+q)
  ((energy r * (kernel p q + kernel q p) + energy p * kernel q r : ℝ) : ℂ) * a q * a r
def vert (n : ℤ) (a : Wave → ℂ) (i : J) : E (sizes i) →ₗ[ℝ] ℝ :=
  let p : Wave := (0,height n i)
  let f := √(shell n i) • pair 2 0
  Complex.reLm.comp ((derivative a p) • f + (derivative a (-p)) • reflect f)
def ansatz (n : ℤ) (m : ℕ) (I : ℝ) (x y : V) (r : Tail n) (p : Wave) :=
  bg n m I r p + Xmap p x + Ymap n p y
def transfer (n : ℤ) (m : ℕ) (ν I : ℝ) (x y : V) (r : Tail n) (z : Z sizes) :=
  let a := ansatz n m I x y r
  (n:ℝ)^4*I - 2*ν*(n:ℝ)^6*I^2 + rawT a + zl (vert n a) z

theorem affine (L : Lin sizes) (b : ℝ) : Separate (fun z => b + zl L z) := by
  intro z i u
  unfold zl
  rw [two_mul,add_add_add_comm,add_add_add_comm b (∑ j, L j (z j)) b _]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j; simp [map_add,map_sub]
  · simp [hj]
def flow (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (ν I : ℝ) (hv : 0 < ν) : Model sizes (Tail n) where
  A := 2
  B := B n
  d := shell n
  D := D n
  ν := ν
  order := increasing hn
  pos := posD hn
  visc := hv
  rest := spectralSeries (weights n m)
  c := fun r => 1/2 - ν*(n:ℝ)^2*I + rawH n (bg n m I r)
  l := fun r => crossH n n (bg n m I r) Xmap
  m := fun r => crossH n n (bg n m I r) (Ymap n)
  L := fun _ _ => 0
  adm := fun _ _ => ⟨le_rfl,Or.inl rfl⟩
  T := transfer n m ν I
  cont := by
    intro x y r
    unfold transfer zl
    have hc (i : J) := (vert n (ansatz n m I x y r) i).continuous_of_finiteDimensional
    fun_prop
  sep := fun _ _ _ => affine _ _

/-- A theorem for the infinite expanded series. Connecting it to a solution's
time derivatives additionally requires convergence and differentiation. -/
theorem quarticSobolev (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m)
    (ν I : ℝ) (hv : 0 < ν) (x : State sizes (Tail n))
    (hx : (flow n hn m ν I hv).report x ∈ interior (range (flow n hn m ν I hv).report)) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal (c * δ^4) ≤ volume ((flow n hn m ν I hv).reachable x δ) :=
  quarticInfinite _ (weights n m) (valid n hm) rfl x hx

end XL.PDE
end

/- SeriesControl -/
noncomputable section
namespace XL
open Real Set
set_option maxHeartbeats 900000
variable {ι : Type} {k : J → ℕ}
theorem weightsContinuous {c : ℕ → ι → ℝ} (hc : ValidWeights c) (j : ℕ) (hj : j ≤ 3) :
    Continuous (spectralSeries c j) := by
  apply Metric.continuous_iff.mpr
  intro b ε he
  have hp : 0 < 1+2*‖b‖ := by positivity
  refine ⟨min 1 (ε/(1+2*‖b‖)), by positivity,fun a ha => ?_⟩
  rw [dist_eq_norm,lt_min_iff] at ha
  have h := lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (a-b) (a+b)
  let f := fun i => c j i*‖a i‖^2 - c j i*‖b i‖^2
  have hf (i : ι) : ‖f i‖ ≤ ‖(a-b) i‖ * ‖(a+b) i‖ := by
    change ‖f i‖ ≤ ‖a i-b i‖ * ‖a i+b i‖
    unfold f
    rw [← mul_sub,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
      ← norm_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hc j hj i).1,
      show (a i-b i)*(a i+b i) = a i^2-b i^2 by ring]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc j hj i).2
  have hf' := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) hf h.1
  have e : ∑' i, f i = spectralSeries c j a - spectralSeries c j b :=
    ((weightedSum hc a j hj).sub (weightedSum hc b j hj)).tsum_eq
  rw [dist_eq_norm,← e]
  refine ((norm_tsum_le_tsum_norm hf').trans ((hf'.tsum_le_tsum hf h.1).trans h.2)).trans_lt ?_
  have h1 := (lt_div_iff₀ hp).mp ha.2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_add_le a b).trans
    (by linarith [norm_le_norm_sub_add a b,ha.1])) (norm_nonneg _)) h1

theorem mixSeries {c : ℕ → ι → ℝ} (hc : ValidWeights c)
    (a b : Seq ι) {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ 1) :
    ∃ u : Seq ι, dist u a ≤ s*(‖a‖+‖b‖) ∧ ∀ j : ℕ, j ≤ 2 →
      spectralSeries c j u = (1-s^2)*spectralSeries c j a+s^2*spectralSeries c j b := by
  let d : Seq ι := ⟨_, a.memℓp.norm.add b.memℓp.norm⟩
  have nd (x : Seq ι) : ‖(⟨_, x.memℓp.norm⟩ : Seq ι)‖ ≤ ‖x‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖‖x i‖‖ ≤ ‖x i‖
    exact le_of_eq (Real.norm_of_nonneg (norm_nonneg _))
  have hd0 : ‖d‖ ≤ ‖a‖ + ‖b‖ :=
    (norm_add_le (⟨_,a.memℓp.norm⟩ : Seq ι) (⟨_,b.memℓp.norm⟩ : Seq ι)).trans (add_le_add (nd a) (nd b))
  choose v hv hd using fun i => blend (a i) (b i) h1 h2
  have he (i : ι) : ‖v i - a i‖ ≤ (s • d) i := by
    change ‖v i - a i‖ ≤ s * (‖a i‖ + ‖b i‖)
    simpa only [dist_eq_norm] using hd i
  have hm : Memℓp (fun i => v i-a i) 2 := (s • d).memℓp.mono he
  have hmv : Memℓp v 2 := by
    have hv' := hm.add a.memℓp
    rwa [show (fun i => v i - a i) + (fun i => a i) = v by funext i; simp] at hv'
  let u : Seq ι := ⟨v,hmv⟩
  refine ⟨u,?_,fun j hj => ?_⟩
  · rw [dist_eq_norm]
    have hle : ‖u-a‖ ≤ ‖s • d‖ :=
      lp.norm_mono (by norm_num) fun i => (he i).trans (le_abs_self _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h1] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hd0 h1)
  have h := ((weightedSum hc a j (by omega)).mul_left (1-s^2)).add
    ((weightedSum hc b j (by omega)).mul_left (s^2))
  refine HasSum.tsum_eq (h.congr_fun ?_)
  intro i
  change c j i * ‖v i‖^2 = (1-s^2)*(c j i*‖a i‖^2)+s^2*(c j i*‖b i‖^2)
  rw [hv]; ring
end XL
end

/- SeriesUniform -/
noncomputable section
namespace XL.Model
open Real MeasureTheory Set
set_option maxHeartbeats 1300000
variable {k : J → ℕ} {ι : Type}
local notation "S" => State k (Seq ι)
variable (M : Model k (Seq ι)) (weights : ℕ → ι → ℝ)
  (hspec : M.rest = spectralSeries weights) (hcw : ValidWeights weights)
def localInterior (x : S) := ∃ r : ℝ, M.report x ∈ interior (M.report '' Metric.ball 0 r)
include hspec hcw
theorem uniformSeries (K : Set S) (hc : IsCompact K)
    (hi : ∀ x ∈ K, M.localInterior x) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ x ∈ K, M.Lower x c δ₀ := by
  have cr : Continuous M.report := by
    refine continuous_pi fun i => ?_
    have hw : Continuous (M.rest i.val) := by rw [hspec]; exact weightsContinuous hcw i.val (by omega)
    simp only [report,mom,zm]
    fun_prop
  let V := fun r : ℝ => interior (M.report '' Metric.ball 0 r)
  have he : K ⊆ ⋃ r, M.report ⁻¹' V r := fun x hx => mem_iUnion.mpr (hi x hx)
  obtain ⟨R,hR⟩ := hc.elim_directed_cover _ (fun r => isOpen_interior.preimage cr
    (t := V r)) he (by
      intro r s
      refine ⟨max r s,preimage_mono (interior_mono (image_mono (Metric.ball_subset_ball
        (le_max_left _ _)))), preimage_mono (interior_mono (image_mono (Metric.ball_subset_ball
        (le_max_right _ _))))⟩)
  let f := fun (p : S × ℝ) (j : Fin 3) => M.report p.1 j - p.2^2*M.reserve j.val
  have cf : Continuous f := by unfold f; fun_prop
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' V R := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = 0 at ht
    subst t
    change f (x,0) ∈ V R
    rw [show f (x,0) = M.report x by ext; simp [f]]
    exact hR hx
  obtain ⟨U,W,_,ho,hU,hW,hw⟩ := generalized_tube_lemma hc isCompact_singleton
    (isOpen_interior.preimage cf) hsub
  obtain ⟨ε,hε,he'⟩ := Metric.isOpen_iff.mp ho 0 (hW (mem_singleton _))
  let e := ε/2
  have he : 0 < e := half_pos hε
  have ew : e ∈ W := he' (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]; unfold e; linarith)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := fun x => x) continuous_id.continuousOn
  let C := |A| + |R|
  let L := e*M.pace + C
  have hL : 0 < L := by
    have := lt_of_lt_of_le zero_lt_one M.pace_one
    unfold L C; positivity
  refine ⟨4*M.ν*M.D*spread M.d*(e/L)^4,L,?_,hL,fun x hx δ hδ hsmall => ?_⟩
  · have := M.visc; have := M.pos; have := spread_pos M.order; positivity
  obtain ⟨y,hy0,hy⟩ := interior_subset (show f (x,e) ∈ V R from hw ⟨hU hx,ew⟩)
  have hxy : ‖x‖+‖y‖ ≤ C := by
    rw [Metric.mem_ball,dist_zero_right] at hy0
    exact add_le_add ((hA x hx).trans (le_abs_self A)) (hy0.le.trans (le_abs_self R))
  let s := δ/L
  have hs : 0 < s := by unfold s; positivity
  have ht := (div_le_one hL).mpr hsmall
  obtain ⟨X,hX,dX⟩ := blend x.1 y.1 hs.le ht
  obtain ⟨Y,hY,dY⟩ := blend x.2.1 y.2.1 hs.le ht
  obtain ⟨z,hz,dz⟩ := blendPi x.2.2.1 y.2.2.1 hs.le ht
  obtain ⟨a,da,ha⟩ := mixSeries hcw x.2.2.2 y.2.2.2 hs.le ht
  have hd : dist (X,Y,z,a) x ≤ s*C := by
    simp only [Prod.dist_eq,max_le_iff]
    simp only [Prod.norm_def] at hxy
    refine ⟨dX.trans ?_,dY.trans ?_,dz.trans ?_,da.trans ?_⟩ <;>
      apply mul_le_mul_of_nonneg_left _ hs.le <;> refine le_trans (add_le_add ?_ ?_) hxy <;>
      first | exact le_max_left _ _ | exact le_max_of_le_right (le_max_left _ _) |
        exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _)) |
        exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  rw [show 4*M.ν*M.D*spread M.d*(e/L)^4*δ^4 = 4*M.ν*M.D*spread M.d*(s*e)^4 by unfold s; ring]
  apply M.areaOfRoom x (X,Y,z,a) δ (s*e) (by positivity)
  · intro j hj
    have ez : zm M.d j z = (1-s^2)*zm M.d j x.2.2.1 + s^2*zm M.d j y.2.2.1 := by
      unfold zm
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hz]; ring
    have ea : M.rest j a = (1-s^2)*M.rest j x.2.2.2 + s^2*M.rest j y.2.2.2 := by
      rw [hspec]
      exact ha j hj
    have ey : M.mom j y = M.mom j x - e^2*M.reserve j := congrFun hy ⟨j,by omega⟩
    simp only [mom,hX,hY,ez,ea] at ey ⊢
    linarith [congrArg (fun u => s^2*u) ey]
  · calc
      _ ≤ s*e*M.pace+s*C := by linarith
      _ = s*L := by unfold L; ring
      _ = δ := div_mul_cancel₀ _ hL.ne'
end XL.Model
namespace XL.PDE
open Set
theorem uniformSobolev (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m)
    (ν I : ℝ) (hv : 0 < ν) (A : Set (State sizes (Tail n))) (hc : IsCompact A)
    (hi : ∀ x ∈ A, (flow n hn m ν I hv).localInterior x) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ x ∈ A, (flow n hn m ν I hv).Lower x c δ₀ :=
  Model.uniformSeries _ (weights n m) rfl (valid n hm) A hc hi

end XL.PDE
end

/- Decay -/
noncomputable section
namespace XL.PDE
open Square Real Filter
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
def L (p : Wave) := 1 + energy p
def decay (a : Wave → ℂ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Wave, ‖a p‖ * L p ^ 3 ≤ C
theorem L1 (p : Wave) : 1 ≤ L p := by unfold L energy; nlinarith
theorem Lpos (p : Wave) : 0 < L p := zero_lt_one.trans_le (L1 p)
theorem energyBound (p : Wave) : |energy p| ≤ L p := by
  have he : 0 ≤ energy p := by unfold energy; positivity
  rw [abs_of_nonneg he]; unfold L; linarith
theorem negL (p : Wave) : L (-p) = L p := by simp [L,energy]
theorem decayAdd {a b : Wave → ℂ} (ha : decay a) (hb : decay b) :
    decay (fun p => a p+b p) := by
  obtain ⟨A,u,h⟩ := ha
  obtain ⟨B,v,g⟩ := hb
  refine ⟨A+B,by positivity,fun p => ?_⟩
  have := Lpos p
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [add_mul]; exact add_le_add (h p) (g p)
theorem decayFinite (s : Finset Wave) (a : Wave → ℂ) (ha : ∀ p, p ∉ s → a p = 0) : decay a := by
  have hh (p : Wave) : 0 ≤ ‖a p‖ * L p^3 := by have := Lpos p; positivity
  refine ⟨∑ p ∈ s, ‖a p‖ * L p^3, Finset.sum_nonneg (fun p _ => hh p),fun p => ?_⟩
  by_cases hp : p ∈ s
  · exact Finset.single_le_sum (f := fun q => ‖a q‖ * L q^3) (fun q _ => hh q) hp
  · rw [ha p hp,norm_zero,zero_mul]; exact Finset.sum_nonneg (fun q _ => hh q)

theorem tailBound (n : ℤ) {m : ℕ} (hm : 12 ≤ m) (I : ℝ) (r : Tail n) :
    ∀ p, ‖bg n m I r p‖ * L p ^ 3 ≤
      ‖posCoeff n m I r (force n)‖ * L (force n)^3 + 2*‖r‖ := by
  let f := force n
  let C := ‖posCoeff n m I r f‖ * L f ^ 3 + 2*‖r‖
  have hp : 0 ≤ ‖posCoeff n m I r f‖ * L f ^ 3 := by have := Lpos f; positivity
  have ha (p : Wave) : ‖posCoeff n m I r p‖ * L p^3 ≤ C := by
    by_cases h : p = f
    · subst p; unfold C; exact le_add_of_nonneg_right (by positivity)
    have hL := Lpos p
    have hl := L1 p
    unfold posCoeff
    rw [ite_eq_right h]
    split_ifs with h'
    · have henergy : 0 ≤ energy p := by unfold energy; positivity
      have hs : √(energy p/L p^(m+1)) ≤ 1/L p^3 := by
        apply (sqrt_le_left (by positivity)).mpr
        rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        calc
          _ ≤ L p*(L p^3)^2 := by gcongr; unfold L; linarith
          _ = L p^7 := by ring
          _ ≤ _ := pow_le_pow_right₀ hl (by omega)
      have hd (j k : Idx n) : ‖(r j : ℂ) + Complex.I * r k‖ ≤ 2*‖r‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,two_mul]
        exact add_le_add (lp.norm_apply_le_norm (by norm_num) r j)
          (lp.norm_apply_le_norm (by norm_num) r k)
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hs (hd _ _) (norm_nonneg _) (by positivity))
        (by positivity)).trans ?_
      unfold C
      rw [show 1/L p^3 * (2*‖r‖) * L p^3 = 2*‖r‖ by field_simp]
      linarith
    · simp only [norm_zero,zero_mul]; unfold C; positivity
  intro p
  unfold bg
  split_ifs
  · exact ha p
  · rw [Complex.norm_conj,← negL p]; exact ha _
theorem tailDecay (n : ℤ) {m : ℕ} (hm : 12 ≤ m) (I : ℝ) (r : Tail n) :
    decay (bg n m I r) :=
  ⟨_, by have := Lpos (force n); positivity,tailBound n hm I r⟩
theorem fullDecay {n : ℤ} (hn : 3 ≤ n) {m : ℕ} (hm : 12 ≤ m) (I : ℝ)
    (x y : V) (r : Tail n) : decay (ansatz n m I x y r) := by
  refine decayAdd (decayAdd (tailDecay n hm I r) (decayFinite (grid n) _ ?_))
    (decayFinite (grid n) _ ?_)
  all_goals
    rintro ⟨a,b⟩ h
    simp [grid,Prod.ext_iff] at h
    simp only [Xmap,Ymap,row,Prod.mk.injEq]
    split_ifs <;> first | omega | simp

theorem majorant : Summable (fun p : Wave => 1 / L p^2) := by
  let g := fun j : ℤ => 1/(1+(j:ℝ)^2)
  have hg : Summable g := by
    apply Summable.of_norm_bounded_eventually
      (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
    filter_upwards [show {j : ℤ | j ≠ 0} ∈ cofinite by simp; exact ⟨⟨-1, by omega⟩,⟨1,by omega⟩⟩] with j hj
    change j ≠ 0 at hj
    unfold g
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hn : 0 ≤ g := by intro i; change 0 ≤ 1/(1+(i:ℝ)^2); positivity
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hg.mul_of_nonneg hg hn hn)
  intro p
  unfold g
  rw [one_div_mul_one_div,pow_two]
  apply one_div_le_one_div_of_le (by positivity)
  have := Lpos p
  unfold L energy
  gcongr <;> nlinarith
end XL.PDE
end

/- Convergence -/
noncomputable section
namespace XL.PDE
open Square Real Set
set_option maxHeartbeats 1300000
theorem kernelBound (p q : Wave) : |kernel p q| ≤ 2*L p*L q := by
  have hx (a : Wave) : |(a.1:ℝ)| ≤ L a := by
    unfold L energy; apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg ((a.1:ℝ)+1),
      sq_nonneg ((a.1:ℝ)-1),sq_nonneg (a.2:ℝ)]
  have hy (a : Wave) : |(a.2:ℝ)| ≤ L a := by
    unfold L energy; apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg ((a.2:ℝ)+1),
      sq_nonneg ((a.2:ℝ)-1),sq_nonneg (a.1:ℝ)]
  have u := Lpos p
  have v := Lpos q
  by_cases h : p = 0
  · subst p; simp [kernel,det]; positivity
  have hsq (j : ℤ) (hj : j ≠ 0) : 1 ≤ (j:ℝ)^2 := by
    have hh : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
    nlinarith [sq_abs (j:ℝ)]
  have he : 1 ≤ energy p := by
    unfold energy
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun t => h (Prod.ext h1 t)
      nlinarith [hsq _ h2]
    · nlinarith [hsq _ h1]
  rw [kernel,abs_div,abs_of_pos (zero_lt_one.trans_le he)]
  refine (div_le_self (abs_nonneg _) he).trans ?_
  unfold det
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul (hy p) (hx q) (abs_nonneg _) u.le,
    mul_le_mul (hx p) (hy q) (abs_nonneg _) u.le]

def weight (a : Wave → ℂ) (p : Wave) := L p * ‖a p‖
variable {a : Wave → ℂ}
theorem wn (a : Wave → ℂ) (p : Wave) : 0 ≤ weight a p := mul_nonneg (Lpos p).le (norm_nonneg _)
theorem absSum (h : decay a) : Summable (weight a) := by
  obtain ⟨C,hC,h⟩ := h
  refine Summable.of_nonneg_of_le (wn _) ?_ (majorant.mul_left C)
  intro p
  have := Lpos p
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  unfold weight
  linarith [h p]
theorem wb (h : decay a) (p : Wave) : weight a p ≤ ∑' q, weight a q :=
  (absSum h).le_tsum p (fun q _ => wn a q)
theorem sumH (h : decay a) (n : ℤ) :
    Summable (fun p : Wave => -(kernel p (force n - p)/(n:ℝ)) * (a p * a (force n-p)).re) := by
  let S := ∑' q, weight a q
  refine Summable.of_norm_bounded ((absSum h).mul_left (2*S/|(n:ℝ)|)) ?_
  intro p
  let q := force n-p
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_div]
  refine (mul_le_mul (div_le_div_of_nonneg_right (kernelBound p q) (abs_nonneg _))
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by have := Lpos p; have := Lpos q; positivity)).trans ?_
  rw [norm_mul]
  calc
    _ = (2*weight a q / |(n:ℝ)|) * weight a p := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (wb h q) (by norm_num))
      (abs_nonneg _)) (wn a p)
theorem sumT (h : decay a) : Summable (fun pq : Wave × Wave =>
    let p := pq.1
    let q := pq.2
    let r := -(p+q)
    energy r * kernel p q * (a p*a q*a r).re) := by
  let S := ∑' q, weight a q
  have w : 0 ≤ weight a := fun p => wn _ p
  refine Summable.of_norm_bounded (((absSum h).mul_of_nonneg (absSum h) w w).mul_left (2*S)) ?_
  rintro ⟨p,q⟩
  let r := -(p+q)
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  have hL := Lpos r
  have h1 := Lpos p
  have h2 := Lpos q
  refine (mul_le_mul (mul_le_mul (energyBound r) (kernelBound p q) (abs_nonneg _) hL.le)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ = 2*weight a r*(weight a p*weight a q) := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wb h r) (by norm_num))
      (mul_nonneg (wn a p) (wn a q))
theorem sumDerivative (h : decay a) (p : Wave) :
    Summable (fun q : Wave =>
      let r := -(p+q)
      ((energy r * (kernel p q + kernel q p) + energy p * kernel q r : ℝ) : ℂ) * a q * a r) := by
  let S := ∑' q, weight a q
  refine Summable.of_norm_bounded ((absSum h).mul_left (6*L p*S)) ?_
  intro q
  let r := -(p+q)
  have hL := Lpos r
  have h1 := Lpos p
  have h2 := Lpos q
  have hu : |energy r * (kernel p q + kernel q p) + energy p * kernel q r| ≤ 6*L p*L q*L r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (energyBound r)
      ((abs_add_le _ _).trans (add_le_add (kernelBound p q) (kernelBound q p))) (abs_nonneg _) hL.le)
      (mul_le_mul (energyBound p) (kernelBound q r) (abs_nonneg _) h1.le)).trans ?_
    exact le_of_eq (by ring)
  dsimp only
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    (norm_nonneg _)).trans ?_
  calc
    _ = 6*L p * weight a r * weight a q := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wb h r) (by positivity)) (wn a q)
end XL.PDE
end

/- Estimates -/
noncomputable section
namespace XL.PDE
open Square Real Set
set_option maxHeartbeats 1300000
def total (a : Wave → ℂ) := ∑' p, weight a p
variable {a : Wave → ℂ}
theorem sumEstimate {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ι → E} {g : ι → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ i, ‖f i‖ ≤ g i) : ‖∑' i, f i‖ ≤ ∑' i, g i :=
  (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum h hg)

theorem estimateH (h : decay a) (n : ℤ) :
    ‖rawH n a‖ ≤ (2/|(n:ℝ)|) * (total a * total a) := by
  let S := ∑' q, weight a q
  refine le_trans (sumEstimate (sumH h n) ((absSum h).mul_left (2*S/|(n:ℝ)|)) ?_) ?_
  swap
  · rw [(absSum h).tsum_mul_left]; unfold total S; exact le_of_eq (by ring)
  intro p
  let q := force n-p
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_div]
  refine (mul_le_mul (div_le_div_of_nonneg_right (kernelBound p q) (abs_nonneg _))
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by have := Lpos p; have := Lpos q; positivity)).trans ?_
  rw [norm_mul]
  calc
    _ = (2*weight a q / |(n:ℝ)|) * weight a p := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (wb h q) (by norm_num))
      (abs_nonneg _)) (wn a p)

theorem estimateT (h : decay a) :
    ‖rawT a‖ ≤ 2 * (total a * total a * total a) := by
  let S := ∑' q, weight a q
  have w : 0 ≤ weight a := fun p => wn _ p
  have u := (absSum h).mul_of_nonneg (absSum h) w w
  refine le_trans (sumEstimate (sumT h) (u.mul_left (2*S)) ?_) ?_
  swap
  · rw [u.tsum_mul_left,← tsum_mul_tsum_of_summable_norm (absSum h).norm (absSum h).norm]
    unfold total S; exact le_of_eq (by ring)
  rintro ⟨p,q⟩
  let r := -(p+q)
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  have hL := Lpos r
  have h1 := Lpos p
  have h2 := Lpos q
  refine (mul_le_mul (mul_le_mul (energyBound r) (kernelBound p q) (abs_nonneg _) hL.le)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ = 2*weight a r*(weight a p*weight a q) := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wb h r) (by norm_num))
      (mul_nonneg (wn a p) (wn a q))

theorem estimateD (h : decay a) (p : Wave) :
    ‖derivative a p‖ ≤ 6*L p*(total a*total a) := by
  let S := ∑' q, weight a q
  refine le_trans (sumEstimate (sumDerivative h p) ((absSum h).mul_left (6*L p*S)) ?_) ?_
  swap
  · rw [(absSum h).tsum_mul_left]; unfold total S; exact le_of_eq (by ring)
  intro q
  let r := -(p+q)
  have hL := Lpos r
  have h1 := Lpos p
  have h2 := Lpos q
  have hu : |energy r * (kernel p q + kernel q p) + energy p * kernel q r| ≤ 6*L p*L q*L r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (energyBound r)
      ((abs_add_le _ _).trans (add_le_add (kernelBound p q) (kernelBound q p))) (abs_nonneg _) hL.le)
      (mul_le_mul (energyBound p) (kernelBound q r) (abs_nonneg _) h1.le)).trans ?_
    exact le_of_eq (by ring)
  dsimp only
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    (norm_nonneg _)).trans ?_
  calc
    _ = 6*L p * weight a r * weight a q := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wb h r) (by positivity)) (wn a q)
end XL.PDE
end

/- Growth -/
noncomputable section
namespace XL
open Real Set
set_option maxHeartbeats 1300000
theorem G.dom {A E : Type} [MetricSpace A] [NormedAddCommGroup E] {x : A} {d : ℕ}
    {f : A → ℝ} {g : A → E} (h : G x d f) (hle : ∀ y, ‖g y‖ ≤ f y) :
    G x d g :=
  h.bound (zero_le_one) (fun y => by rw [one_mul,Real.norm_eq_abs]; exact (hle y).trans (le_abs_self _))
theorem G.size {A E : Type} [MetricSpace A] [NormedAddCommGroup E] {x : A} {d : ℕ}
    {f : A → E} (h : G x d f) : G x d (fun y => ‖f y‖) :=
  h.bound zero_le_one (fun y => by rw [one_mul,Real.norm_of_nonneg (norm_nonneg _)])
namespace PDE
open Square
abbrev Space (n : ℤ) := State sizes (Tail n)
def center (n : ℤ) (z : Z sizes) : Space n := (0,0,z,0)
variable {n : ℤ} {m : ℕ}
theorem smallTail (n : ℤ) (z : Z sizes) : G (center n z) 1 (fun y => y.2.2.2) := by
  apply G.small
  intro y
  simp only [center,Prod.dist_eq,dist_zero_right]
  exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
theorem smallX (n : ℤ) (z : Z sizes) : G (center n z) 1 (fun y => y.1) := by
  apply G.small
  intro y
  simp only [center,Prod.dist_eq,dist_zero_right]
  exact le_max_left _ _
theorem smallY (n : ℤ) (z : Z sizes) : G (center n z) 1 (fun y => y.2.1) := by
  apply G.small
  intro y
  simp only [center,Prod.dist_eq,dist_zero_right]
  exact le_max_of_le_right (le_max_left _ _)
theorem smallBg (n : ℤ) (hm : 12 ≤ m) (z : Z sizes) :
    G (center n z) 1 (fun y => total (bg n m 0 y.2.2.2)) := by
  let f := force n
  let A := ‖(n:ℂ)‖ * √(weights n m 0 none)
  have hc : G (center n z) 1 (fun y => ‖posCoeff n m 0 y.2.2.2 f‖) := by
    refine ((smallTail n z).size.scale A).dom ?_
    intro y
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simp only [posCoeff,f,↓reduceIte,Complex.ofReal_zero,neg_zero,zero_add,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
    unfold A
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) _ _) (by positivity)
  have hC := (hc.scale (L f^3)).add ((smallTail n z).size.scale 2)
  refine (hC.scale (∑' p : Wave, 1/L p^2)).dom ?_
  intro y
  let r := y.2.2.2
  let C := L f^3 * ‖posCoeff n m 0 r f‖ + 2*‖r‖
  change ‖total (bg n m 0 r)‖ ≤ _ * C
  unfold total
  rw [Real.norm_of_nonneg (tsum_nonneg (wn _)),← majorant.tsum_mul_right]
  refine (absSum (tailDecay n hm 0 r)).tsum_le_tsum ?_ (majorant.mul_right C)
  intro p
  have hp := Lpos p
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  unfold weight C f
  linarith [tailBound n hm 0 r p]

theorem totalPlus {a b : Wave → ℂ} (ha : decay a) (hb : decay b) :
    total (fun p => a p+b p) ≤ total a + total b := by
  unfold total
  rw [← (absSum ha).tsum_add (absSum hb)]
  refine (absSum (decayAdd ha hb)).tsum_le_tsum ?_ ((absSum ha).add (absSum hb))
  intro i
  unfold weight
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Lpos i).le

theorem finiteRow {f : Space n → V} {z : Z sizes} (hf : G (center n z) 1 f)
    (F : Wave → CMap 4) (hs : ∀ p, p ∉ grid n → F p = 0) :
    G (center n z) 1 (fun y => total (fun p => F p (f y))) := by
  have he (y : Space n) : total (fun p => F p (f y)) =
      ∑ p ∈ grid n, L p * ‖F p (f y)‖ := by
    apply tsum_eq_sum
    intro p hp
    simp [weight,hs p hp]
  simp only [he]
  exact G.sum (grid n) (fun p y => L p * ‖F p (f y)‖) fun p _ => (hf.lin (F p)).size.scale _

def main (m : ℕ) (y : Space n) := ansatz n m 0 y.1 y.2.1 y.2.2.2
theorem mainSmall (hn : 3 ≤ n) (hm : 12 ≤ m) (z : Z sizes) :
    G (center n z) 1 (fun y => total (main m y)) := by
  have hx : ∀ p, p ∉ grid n → Xmap p = 0 := by
    rintro ⟨a,b⟩ h
    simp [grid,Prod.ext_iff] at h
    simp only [Xmap,row,Prod.mk.injEq]
    split_ifs <;> first | omega | simp
  have hy : ∀ p, p ∉ grid n → Ymap n p = 0 := by
    rintro ⟨a,b⟩ h
    simp [grid,Prod.ext_iff] at h
    simp only [Ymap,row,Prod.mk.injEq]
    split_ifs <;> first | omega | simp
  refine (((smallBg n hm z).add (finiteRow (smallX n z) _ hx)).add
    (finiteRow (smallY n z) _ hy)).dom ?_
  intro y
  unfold total
  rw [Real.norm_of_nonneg (tsum_nonneg (wn _))]
  have ha := tailDecay n hm 0 y.2.2.2
  have hb := decayFinite (grid n) (fun p => Xmap p y.1) (fun p hp => by simp [hx p hp])
  have hc := decayFinite (grid n) (fun p => Ymap n p y.2.1) (fun p hp => by simp [hy p hp])
  exact (totalPlus (decayAdd ha hb) hc).trans (add_le_add_left (totalPlus ha hb) _)
end PDE
end XL
end

/- SmoothTransfer -/
noncomputable section
namespace XL.PDE
open Square Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
variable {n : ℤ} {m : ℕ}
theorem smallCross (hm : 12 ≤ m) {z : Z sizes} {f : Space n → V}
    (hf : G (center n z) 1 f) (F : Wave → CMap 4) :
    G (center n z) 2 (fun y => crossH n n (bg n m 0 y.2.2.2) F (f y)) := by
  simp only [crossH,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
  refine G.sum _ (fun p (y : Space n) => -((kernel p (force n-p)+kernel (force n-p) p)/(n:ℝ)) *
    (bg n m 0 y.2.2.2 (force n-p) * F p (f y)).re) ?_
  intro p _
  have hp : G (center n z) 1 (fun y => bg n m 0 y.2.2.2 (force n-p)) := by
    refine (smallBg n hm z).dom ?_
    intro y
    exact (le_mul_of_one_le_left (norm_nonneg _) (L1 _)).trans (wb (tailDecay n hm 0 y.2.2.2) _)
  exact (hp.mul (hf.lin _)).re.scale _

def injection (m : ℕ) (y : Space n) :=
  let a := bg n m 0 y.2.2.2
  rawH n a + (crossH n n a Xmap y.1 + crossH n n a (Ymap n) y.2.1 + (-D n)*⟪y.1,y.2.1⟫)
theorem smallH (n : ℤ) (hm : 12 ≤ m) (z : Z sizes) :
    G (center n z) 2 (injection m) := by
  have h := smallBg n hm z
  have hh : G (center n z) 2 (fun y => ⟪y.1,y.2.1⟫) :=
    (smallX n z).prod (smallY n z) fun _ => by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
  exact (((h.mul h).scale _).dom (fun y => estimateH (tailDecay n hm 0 y.2.2.2) n)).add
    (((smallCross hm (smallX n z) Xmap).add (smallCross hm (smallY n z) (Ymap n))).add
      (hh.scale _))

theorem zNear (n : ℤ) (z : Z sizes) (i : J) (y : Space n) :
    dist (y.2.2.1 i) (z i) ≤ dist y (center n z) := by
  simp only [center,Prod.dist_eq]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (dist_le_pi_dist _ _ i)))
def tr (m : ℕ) (y : Space n) := rawT (main m y) + zl (vert n (main m y)) y.2.2.1
theorem smallT (hn : 3 ≤ n) (hm : 12 ≤ m) (z : Z sizes) :
    G (center n z) 2 (tr m) := by
  have ha := mainSmall hn hm z
  have hd (y : Space n) : decay (main m y) := fullDecay hn hm 0 _ _ _
  have ht : G (center n z) 3 (fun y => rawT (main m y)) :=
    (((ha.mul ha).mul ha).scale 2).dom (fun y => estimateT (hd y))
  have hg (p : Wave) : G (center n z) 2 (fun y => derivative (main m y) p) :=
    ((ha.mul ha).scale _).dom (fun y => estimateD (hd y) p)
  refine (ht.weaken (by decide : 2 ≤ 3)).add ?_
  unfold zl
  refine G.sum _ (fun i (y : Space n) => vert n (main m y) i (y.2.2.1 i)) ?_
  intro i _
  have hz : G (center n z) 0 (fun y => y.2.2.1 i) := by
    refine ⟨1+‖z i‖,by positivity,fun δ _ h1 y hy => ?_⟩
    have hh := (zNear n z i y).trans (hy.trans h1)
    rw [dist_eq_norm] at hh
    rw [pow_zero,mul_one]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hh _)
  let p : Wave := (0,height n i)
  let f := √(shell n i) • pair 2 0
  exact (((hg p).mul (hz.lin f)).add ((hg (-p)).mul (hz.lin (reflect f)))).re

theorem smallRest (n : ℤ) (hm : 12 ≤ m) (z : Z sizes) (j : ℕ) (hj : j ≤ 3) :
    G (center n z) 2 (fun y => spectralSeries (weights n m) j y.2.2.2) := by
  refine (smallTail n z).sq.dom ?_
  intro y
  let r := y.2.2.2
  unfold spectralSeries
  rw [Real.norm_of_nonneg (tsum_nonneg (fun i => mul_nonneg ((valid n hm) j hj i).1 (sq_nonneg _)))]
  exact ((weightedSum (valid n hm) r j hj).summable.tsum_le_tsum
    (fun i => mul_le_of_le_one_left (sq_nonneg _) ((valid n hm) j hj i).2)
    (seqSum r).summable).trans (seqSum r).tsum_eq.le
end XL.PDE
end

/- SmoothUpper -/
noncomputable section
namespace XL.PDE
open Real Set MeasureTheory
set_option maxHeartbeats 1800000
variable {n : ℤ} {m : ℕ}
def extMom (m j : ℕ) (y : Space n) :=
    (2:ℝ)^j * ‖y.1‖^2 + Square.B n ^ j * ‖y.2.1‖^2 +
    shell n 3 ^ j * ‖y.2.2.1 3‖^2 + spectralSeries (weights n m) j y.2.2.2
def coefA (d : J → ℝ) := d 0 + d 1 + d 2
def coefB (d : J → ℝ) := d 0*d 1 + d 0*d 2 + d 1*d 2
def coefC (d : J → ℝ) := d 0*d 1*d 2
def remainderQ (m : ℕ) (y : Space n) :=
  extMom m 3 y + (-coefA (shell n))*extMom m 2 y +
    coefB (shell n)*extMom m 1 y + (-coefC (shell n))*extMom m 0 y
theorem eliminate (hn : 3 ≤ n) (m : ℕ) {ν : ℝ} (hv : 0 < ν) (y : Space n) :
    let M := flow n hn m ν 0 hv
    remainderQ m y = M.mom 3 y - coefA (shell n)*M.mom 2 y +
      coefB (shell n)*M.mom 1 y - coefC (shell n)*M.mom 0 y := by
  simp only [remainderQ,extMom,Model.mom,flow,zm,Fin.sum_univ_four,coefA,coefB,coefC]
  ring

theorem smallQ (n : ℤ) (hm : 12 ≤ m) (z : Z sizes) (hz : z 3 = 0) :
    G (center n z) 2 (remainderQ m) := by
  have hh : G (center n z) 1 (fun y => y.2.2.1 3) := by
    apply G.small
    intro y
    simpa only [hz,dist_zero_right] using zNear n z 3 y
  have he (j : ℕ) (hj : j ≤ 3) : G (center n z) 2 (extMom m j) :=
    ((((smallX n z).sq.scale _).add ((smallY n z).sq.scale _)).add
      (hh.sq.scale _)).add (smallRest n hm z j hj)
  exact (((he 3 le_rfl).add ((he 2 (by decide)).scale _)).add
    ((he 1 (by decide)).scale _)).add ((he 0 (by decide)).scale _)

theorem upperSobolev (hn : 3 ≤ n) (hm : 12 ≤ m) {ν : ℝ} (hv : 0 < ν)
    (z : Z sizes) (hz : z 3 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      volume ((flow n hn m ν 0 hv).reachable (center n z) δ) ≤ ENNReal.ofReal (C * δ^4) := by
  let M := flow n hn m ν 0 hv
  let x := center n z
  obtain ⟨a,ha,ha'⟩ := smallH n hm z
  let P := fun y : Space n => tr m y + (-2*ν) * remainderQ m y
  have cp : G x 2 P := (smallT hn hm z).add ((smallQ n hm z hz).scale _)
  obtain ⟨b,hb,hb'⟩ := cp
  let c := -2*ν*(coefA (shell n)*M.mom 2 x - coefB (shell n)*M.mom 1 x + coefC (shell n)*M.mom 0 x)
  refine ⟨4*a*b+1,by positivity,fun δ hδ h1 => ?_⟩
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
  refine (measure_mono incl).trans ?_
  unfold U W
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [show 0 ≤ a*δ^2 by positivity])]
  exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ δ^4 by positivity])
end XL.PDE
end

/- SmoothSharp -/
noncomputable section
namespace XL.PDE
open Real Set MeasureTheory
set_option maxHeartbeats 1500000
abbrev Report := Fin 3 → ℝ
def lag (a b c : ℝ) (v : Report) :=
   (v 2 - (b+c)*v 1 + b*c*v 0) / ((a-b)*(a-c))
def triReport (a b c : ℝ) : Report := fun i => a^i.val+b^i.val+c^i.val
def region (a b c : ℝ) := {v : Report | 0 < lag a b c v ∧ 0 < lag b a c v ∧ 0 < lag c a b v}
theorem openRegion (a b c : ℝ) : IsOpen (region a b c) := by
  have hc (x y z : ℝ) : Continuous (lag x y z) := by unfold lag; fun_prop
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) (hc a b c)).inter
    ((isOpen_lt (continuous_const (y := (0:ℝ))) (hc b a c)).inter
     (isOpen_lt (continuous_const (y := (0:ℝ))) (hc c a b)))
theorem triInside {a b c : ℝ} (hab : a < b) (hbc : b < c) : triReport a b c ∈ region a b c := by
  have h1 := sub_ne_zero.mpr hab.ne
  have h2 := sub_ne_zero.mpr hbc.ne
  have h3 := sub_ne_zero.mpr (hab.trans hbc).ne
  have h4 := sub_ne_zero.mpr hab.ne'
  have h5 := sub_ne_zero.mpr hbc.ne'
  have h6 := sub_ne_zero.mpr (hab.trans hbc).ne'
  simp [region,lag,triReport]
  repeat' constructor
  all_goals
    apply lt_of_lt_of_eq zero_lt_one
    field_simp
    ring

theorem inverse {a b c : ℝ} (hab : a < b) (hbc : b < c) (v : Report) (j : Fin 3) :
    a^j.val*lag a b c v + b^j.val*lag b a c v + c^j.val*lag c a b v = v j := by
  have h1 := sub_ne_zero.mpr hab.ne
  have h2 := sub_ne_zero.mpr hbc.ne
  have h3 := sub_ne_zero.mpr (hab.trans hbc).ne
  have h4 := sub_ne_zero.mpr hab.ne'
  have h5 := sub_ne_zero.mpr hbc.ne'
  have h6 := sub_ne_zero.mpr (hab.trans hbc).ne'
  have hj := (show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) j
  rcases hj with rfl|rfl|rfl <;> norm_num [lag] <;> field_simp <;> ring

def synth (w : Z sizes) (a b c : ℝ) (v : Report) : Z sizes :=
  fun i => (![√(lag a b c v),√(lag b a c v),√(lag c a b v),0] i) • w i
theorem realize {n : ℤ} (hn : 3 ≤ n) (m : ℕ) {ν : ℝ} (hv : 0 < ν)
    (w : Z sizes) (hw : ∀ i, ‖w i‖ = 1) (v : Report)
    (h : v ∈ region (shell n 0) (shell n 1) (shell n 2)) :
    (flow n hn m ν 0 hv).report
      (center n (synth w (shell n 0) (shell n 1) (shell n 2) v)) = v := by
  rcases h with ⟨ha,hb,hc⟩
  have hd := increasing hn
  funext j
  have zeroSpec : spectralSeries (weights n m) j.val 0 = 0 := by simp [spectralSeries]
  simp only [Model.report,Model.mom,flow,center,zeroSpec,zm,Fin.sum_univ_four]
  simpa [synth,norm_smul,hw,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,Real.sq_sqrt hc.le] using
    inverse hd.1 hd.2.1 v j

theorem sharpSobolev (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m) (ν : ℝ) (hv : 0 < ν) :
    let M := flow n hn m ν 0 hv
    ∃ x : Space n, M.report x ∈ interior (range M.report) ∧
      ∃ c C δ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ENNReal.ofReal (c*δ^4) ≤ volume (M.reachable x δ) ∧
        volume (M.reachable x δ) ≤ ENNReal.ofReal (C*δ^4) := by
  let M := flow n hn m ν 0 hv
  obtain ⟨w,hw⟩ := dirs (M.adm 0) 0
  let a := shell n 0
  let b := shell n 1
  let c := shell n 2
  let v := triReport a b c
  let z := synth w a b c v
  have hz : z 3 = 0 := by simp [z,synth]
  have hd := increasing hn
  have ht : v ∈ region a b c := triInside hd.1 hd.2.1
  have hr := realize hn m hv w (fun i => (hw i).1)
  have hi : M.report (center n z) ∈ interior (range M.report) := by
    have eq : M.report (center n z) = v := hr v ht
    rw [eq]
    exact mem_interior.mpr ⟨region a b c,fun u hu => ⟨_,hr u hu⟩,openRegion a b c,ht⟩
  obtain ⟨l,d,hl,hd',lo⟩ := quarticSobolev n hn m hm ν 0 hv _ hi
  obtain ⟨C,hC,up⟩ := upperSobolev hn hm hv z hz
  exact ⟨_,hi,l,C,min d 1,hl,hC,lt_min hd' zero_lt_one,fun δ hp hs =>
    ⟨lo δ hp (le_min_iff.mp hs).1,up δ hp (le_min_iff.mp hs).2⟩⟩

end XL.PDE
end

/- FullUniform -/
noncomputable section
namespace XL.PDE
open Real Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
theorem scaledTri {a b c : ℝ} (hab : a < b) (hbc : b < c) {t : ℝ} (ht : 0 < t) :
    t • triReport a b c ∈ region a b c := by
  have he (r s u : ℝ) (v : Report) : lag r s u (t • v) = t * lag r s u v := by
    simp only [lag,Pi.smul_apply,smul_eq_mul]; ring
  obtain ⟨h1,h2,h3⟩ := triInside hab hbc
  simp only [region,mem_ofPred_eq,he]
  exact ⟨mul_pos ht h1,mul_pos ht h2,mul_pos ht h3⟩

theorem interiorBounded {n : ℤ} (hn : 3 ≤ n) (m : ℕ) {ν I : ℝ} (hv : 0 < ν)
    (x : Space n) (hx : (flow n hn m ν I hv).report x ∈ interior (range (flow n hn m ν I hv).report)) :
    (flow n hn m ν I hv).localInterior x := by
  let M := flow n hn m ν I hv
  let a := shell n 0
  let b := shell n 1
  let c := shell n 2
  let f := fun t : ℝ => M.report x - t • triReport a b c
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 ∈ interior (range M.report) := by simpa [f,M] using hx
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hf) 0 h0
  let t := ε/2
  have ht : 0 < t := half_pos hε
  obtain ⟨y,hy⟩ := interior_subset (show f t ∈ interior (range M.report) from he
    (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; unfold t; linarith))
  obtain ⟨w,hw⟩ := dirs (M.adm y.2.2.2) y.2.2.1
  let v := fun u => u-M.report y
  let B := fun u => synth w a b c (v u)
  let F := fun u => (y.1,y.2.1,y.2.2.1 + B u,y.2.2.2)
  have cv : Continuous v := by unfold v; fun_prop
  have cb : Continuous B := by
    unfold B synth
    apply continuous_pi
    intro i
    have hh := (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
    rcases hh with rfl|rfl|rfl|rfl <;> simp [lag] <;> fun_prop
  have cf : Continuous F := by unfold F; fun_prop
  have reg : v (M.report x) ∈ region a b c := by
    change M.report x - M.report y ∈ _
    rw [hy]
    unfold f
    rw [sub_sub_cancel]
    exact scaledTri (increasing hn).1 (increasing hn).2.1 ht
  let R := ‖F (M.report x)‖ + 1
  refine ⟨R,mem_interior.mpr ⟨(v ⁻¹' region a b c) ∩ F ⁻¹' Metric.ball 0 R,?_,
    ((openRegion _ _ _).preimage cv).inter (Metric.isOpen_ball.preimage cf),
    ⟨reg,by change F (M.report x) ∈ Metric.ball 0 R; rw [Metric.mem_ball,dist_zero_right]; unfold R; linarith⟩⟩⟩
  rintro u ⟨hu,hd⟩
  refine ⟨F u,hd,?_⟩
  have heq : (flow n hn m ν 0 hv).report (center n (B u)) = v u :=
    realize hn m hv w (fun i => (hw i).1) _ hu
  have add (j : ℕ) : zm (shell n) j (y.2.2.1 + B u) =
      zm (shell n) j y.2.2.1 + zm (shell n) j (B u) := by
    unfold zm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have ho : ⟪y.2.2.1 i,B u i⟫ = 0 := by
      unfold B synth
      rw [real_inner_smul_right,(hw i).2.1,mul_zero]
    rw [Pi.add_apply,inc ho,mul_add]
  funext j
  have h := congrFun heq j
  have h0' : spectralSeries (weights n m) j.val 0 = 0 := by simp [spectralSeries]
  simp only [v,center,Pi.sub_apply,M,flow,Model.report,Model.mom,h0',norm_zero,F,add] at h ⊢
  linarith

theorem compactSobolev (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m)
    (ν I : ℝ) (hv : 0 < ν) (A : Set (State sizes (Tail n))) (hc : IsCompact A)
    (hi : ∀ x ∈ A, (flow n hn m ν I hv).report x ∈ interior (range (flow n hn m ν I hv).report)) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ x ∈ A, (flow n hn m ν I hv).Lower x c δ₀ :=
  uniformSobolev n hn m hm ν I hv A hc (fun x hx => interiorBounded hn m hv x (hi x hx))

end XL.PDE
end

/- Coding -/
noncomputable section
namespace XL.Code
open MeasureTheory Set Real
set_option maxHeartbeats 1500000
abbrev Pair := ℝ × ℝ
abbrev Path := ℝ → Pair
def box (c : Pair) (r : ℝ) :=
  Icc (c.1-r) (c.1+r) ×ˢ Icc (c.2-r) (c.2+r)
theorem inside {p c : Pair} {r : ℝ} (h : |p.1-c.1| ≤ r) (k : |p.2-c.2| ≤ r) :
    p ∈ box c r := by
  rcases abs_le.mp h with ⟨a,b⟩
  rcases abs_le.mp k with ⟨d,e⟩
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩
theorem cost {S : Set Pair} {c δ r : ℝ} (hr : 0 ≤ r)
    (lo : ENNReal.ofReal (c*δ^4) ≤ volume S) {ι : Type} [Fintype ι] (f : ι → Pair)
    (covers : ∀ p ∈ S, ∃ i, p ∈ box (f i) r) :
    c*δ^4 ≤ (Fintype.card ι : ℝ) * (2*r)^2 := by
  have sub : S ⊆ ⋃ i, box (f i) r := fun p hp => mem_iUnion.mpr (covers p hp)
  have size (i : ι) : volume (box (f i) r) = ENNReal.ofReal ((2*r)^2) := by
    unfold box
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have h := (lo.trans (measure_mono sub)).trans (measure_iUnion_le _)
  rw [tsum_fintype] at h
  simp only [size,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

def path (b : Path) (a v : ℝ) (u : Pair) (t : ℝ) : Pair :=
  ((b t).1+t^2/2*u.1, (b t).2+t^2/2*(a*u.1-v*u.2))
def close (y z : Pair) (ε : ℝ) := |y.1-z.1| ≤ ε ∧ |y.2-z.2| ≤ ε
def readout (b : Path) (a v h : ℝ) (y : Pair) : Pair :=
  let p := 2*(y.1-(b h).1)/h^2
  (p,(a*p-2*(y.2-(b h).2)/h^2)/v)
def gain (a v : ℝ) := 3+3*(|a|+1)/v
theorem decode {b : Path} {a v h : ℝ} (hv : 0 < v) (hh : 0 < h) {u y z : Pair}
    (hy : close y (path b a v u h) (h^3/2)) (hz : close y z (h^3)) :
    u ∈ box (readout b a v h z) (gain a v * h) := by
  let p := 2*(z.1-(b h).1)/h^2
  let q := 2*(z.2-(b h).2)/h^2
  have aux (w Y Z B : ℝ) (h1 : |Y-(B+h^2/2*w)| ≤ h^3/2) (h2 : |Y-Z| ≤ h^3) :
      |w-2*(Z-B)/h^2| ≤ 3*h := by
    rw [sub_div' (by positivity : h^2 ≠ 0),abs_div,abs_of_pos (by positivity : 0 < h^2),
      div_le_iff₀ (by positivity)]
    obtain ⟨l,r⟩ := abs_le.mp h1
    obtain ⟨l',r'⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e1 : |u.1-p| ≤ 3*h := aux _ _ _ _ hy.1 hz.1
  have e2 : |a*u.1-v*u.2-q| ≤ 3*h := aux _ _ _ _ hy.2 hz.2
  apply inside
  · exact e1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hh.le)
  · change |u.2 - (a*p-q)/v| ≤ _
    rw [show u.2 - (a*p-q)/v = (a*(u.1-p)-(a*u.1-v*u.2-q))/v by field_simp; ring,
      abs_div,abs_of_pos hv,div_le_iff₀ hv]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    unfold gain
    conv_rhs => field_simp
    linarith [mul_le_mul_of_nonneg_left e1 (abs_nonneg a),mul_pos hv hh]

variable {B : Type} {S : Set B} {U : B → Pair} {Y : B → Path}
def Reliable {ι : Type} (S : Set B) (Y : B → Path) (h : ℝ) (D : ι → Path) :=
  ∀ x ∈ S, ∃ i, ∀ t ∈ Icc h (2*h), close (Y x t) (D i t) (h^3)
def Expansion (S : Set B) (Y : B → Path) (U : B → Pair) (a v h : ℝ) (b : Path) :=
  ∀ x ∈ S, ∀ t ∈ Icc h (2*h), close (Y x t) (path b a v (U x) t) (h^3/2)
theorem lower {a v h c δ : ℝ} {b : Path} (hv : 0 < v) (hh : 0 < h)
    (lo : ENNReal.ofReal (c*δ^4) ≤ volume (U '' S)) (ex : Expansion S Y U a v h b)
    {ι : Type} [Fintype ι] {D : ι → Path} (good : Reliable S Y h D) :
    c*δ^4 ≤ (Fintype.card ι : ℝ) * (2*gain a v*h)^2 := by
  rw [mul_assoc (2:ℝ)]
  apply cost (by unfold gain; positivity) lo (fun i => readout b a v h (D i h))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := good x hx
  have ht : h ∈ Icc h (2*h) := ⟨le_rfl,by linarith⟩
  exact ⟨i,decode hv hh (ex x hx h ht) (hi h ht)⟩
end XL.Code
end

/- GridCode -/
noncomputable section
namespace XL.Code
open Set Real
set_option maxHeartbeats 900000
def cells (r e : ℝ) := ⌈2*r/e⌉₊+1
def approx (p r e : ℝ) (i : Fin (cells r e)) := p-r+i.val*e
theorem mesh {x p r e : ℝ} (he : 0 < e) (h : |x-p| ≤ r) :
    ∃ i : Fin (cells r e), |x-approx p r e i| ≤ e := by
  let t := (x-(p-r))/e
  have ht : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp h).1]) he.le
  have hu : t ≤ 2*r/e :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp h).2]) he.le
  have hi : ⌊t⌋₊ ≤ ⌈2*r/e⌉₊ := by exact_mod_cast (Nat.floor_le ht).trans (hu.trans (Nat.le_ceil _))
  refine ⟨⟨⌊t⌋₊,Nat.lt_succ_of_le hi⟩,?_⟩
  have l := (le_div_iff₀ he).mp (Nat.floor_le ht)
  have u := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one t)
  simp only [approx]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def step (a v h : ℝ) := h/(4*(1+|a|+|v|))
theorem pathError {a v h t : ℝ} {u w : Pair} {b : Path} (hh : 0 < h) (ht : t ∈ Icc h (2*h))
    (h1 : |u.1-w.1| ≤ step a v h) (h2 : |u.2-w.2| ≤ step a v h) :
    close (path b a v u t) (path b a v w t) (h^3/2) := by
  have hs : 0 < step a v h := by unfold step; positivity
  have he : (1+|a|+|v|)*step a v h = h/4 := by unfold step; field_simp
  have he' : step a v h ≤ h/4 := by
    linarith [show 0 ≤ |a| * step a v h by positivity,show 0 ≤ |v| * step a v h by positivity]
  have hw : |a*(u.1-w.1)-v*(u.2-w.2)| ≤ h/4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg a),mul_le_mul_of_nonneg_left h2 (abs_nonneg v)]
  have aux (z : ℝ) (hz : |z| ≤ h/4) : |t^2/2*z| ≤ h^3/2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/2)]
    have hb : t^2/2 ≤ 2*h^2 := by nlinarith [ht.1,ht.2]
    exact (mul_le_mul hb hz (abs_nonneg _) (by positivity)).trans (by linarith)
  unfold close path
  dsimp only
  constructor
  · rw [show (b t).1+t^2/2*u.1-((b t).1+t^2/2*w.1) = t^2/2*(u.1-w.1) by ring]
    exact aux _ (h1.trans he')
  · rw [show (b t).2+t^2/2*(a*u.1-v*u.2)-((b t).2+t^2/2*(a*w.1-v*w.2)) =
        t^2/2*(a*(u.1-w.1)-v*(u.2-w.2)) by ring]
    exact aux _ hw

theorem upper {B : Type} {S : Set B} {U : B → Pair} {Y : B → Path}
    {a v h r : ℝ} {b : Path} (hh : 0 < h) (hr : 0 ≤ r)
    (ex : Expansion S Y U a v h b) (p : Pair) (bound : ∀ x ∈ S, U x ∈ box p r) :
    ∃ m : ℕ, (m:ℝ) ≤ (2+2*r/step a v h)^2 ∧
      ∃ D : Fin m → Path, Reliable S Y h D := by
  let e := step a v h
  have he : 0 < e := by unfold e step; positivity
  let m := cells r e
  let F : Fin m × Fin m → Path := fun ij =>
    path b a v (approx p.1 r e ij.1,approx p.2 r e ij.2)
  let eqv := Fintype.equivFin (Fin m × Fin m)
  refine ⟨Fintype.card (Fin m × Fin m),?_,F ∘ eqv.symm,fun x hx => ?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,← pow_two]
    have hm : (m:ℝ) ≤ 2+2*r/e := by
      unfold m cells; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*r/e)]
    exact pow_le_pow_left₀ (by positivity) hm 2
  obtain ⟨⟨l,u⟩,⟨s,t⟩⟩ := bound x hx
  obtain ⟨i,hi⟩ := mesh (x := (U x).1) (p := p.1) (r := r) he
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨j,hj⟩ := mesh (x := (U x).2) (p := p.2) (r := r) he
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  refine ⟨eqv (i,j),fun z hz => ?_⟩
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  have hw : close (path b a v (U x) z) (F (i,j) z) (h^3/2) :=
    pathError (w := (approx p.1 r e i,approx p.2 r e j)) hh hz hi hj
  have ha := ex x hx z hz
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add ha.1 hw.1).trans (by linarith)),
    (abs_sub_le _ _ _).trans ((add_le_add ha.2 hw.2).trans (by linarith))⟩


end XL.Code
end

/- Taylor -/
noncomputable section
namespace XL.Code
open Set Real MeasureTheory
set_option maxHeartbeats 1000000
def cubic (b : Path) (J : Pair) : Path :=
  fun t => ((b t).1 + t^3/6*J.1, (b t).2+t^3/6*J.2)

theorem fromTaylor {B : Type} {S : Set B} {U J : B → Pair} {Y : B → Path}
    {a v h R : ℝ} {b : Path} {J₀ : Pair} (hh : 0 < h) (hr : 0 ≤ R) (hR : 64*R*h ≤ 1)
    (hj : ∀ x ∈ S, close (J x) J₀ (1/8))
    (ht : ∀ x ∈ S, ∀ t ∈ Icc h (2*h),
      close (Y x t) (path (cubic b (J x)) a v (U x) t) (R*t^4)) :
    Expansion S Y U a v h (cubic b J₀) := by
  intro x hx t htime
  have ht0 := hh.trans_le htime.1
  have he : R*t^4 ≤ h^3/4 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htime.2 4) hr
    linarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ h^3 by positivity)]
  have he' : t^3/6*(1/8) ≤ h^3/4 := by
    linarith [pow_le_pow_left₀ ht0.le htime.2 3, show 0 ≤ h^3 by positivity]
  have aux (w u l j k : ℝ) (hz : |w-(l+t^3/6*j+u)| ≤ R*t^4) (hd : |j-k| ≤ 1/8) :
      |w-(l+t^3/6*k+u)| ≤ h^3/2 := by
    rw [show w-(l+t^3/6*k+u) = w-(l+t^3/6*j+u)+t^3/6*(j-k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^3/6)]
    linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ t^3/6)]
  exact ⟨aux _ _ _ _ _ (ht x hx t htime).1 (hj x hx).1,
         aux _ _ _ _ _ (ht x hx t htime).2 (hj x hx).2⟩

theorem messageRate {B : Type} {S : Set B} {U : B → Pair} {Y : B → Path}
    {a v h c δ : ℝ} {b : Path} (hv : 0 < v) (hh : 0 < h)
    (lo : ENNReal.ofReal (c*δ^4) ≤ volume (U '' S)) (ex : Expansion S Y U a v h b)
    {ι : Type} [Fintype ι] [Nonempty ι] {D : ι → Path} (good : Reliable S Y h D) :
    min 1 (c/(2*gain a v)^2)/4 * (1+δ^2/h)^2 ≤ (Fintype.card ι : ℝ) := by
  let A := (2*gain a v)^2
  have ha : 0 < A := by unfold A gain; positivity
  have hn : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hc : c/A * (δ^2/h)^2 ≤ Fintype.card ι := by
    rw [div_pow,div_mul_div_comm,div_le_iff₀ (by positivity)]
    unfold A
    linarith [lower hv hh lo ex good]
  let k := min 1 (c/A)
  have hu : k ≤ 1 := min_le_left _ _
  have hw : k*(δ^2/h)^2 ≤ Fintype.card ι :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hc
  change k/4*(1+δ^2/h)^2 ≤ _
  by_cases hk : 0 ≤ k
  · linarith [mul_nonneg hk (sq_nonneg (1-δ^2/h))]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (by positivity)
end XL.Code
end

/- Kernel dependency report -/
