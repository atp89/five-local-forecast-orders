module

public import FivePDE
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

-- Source module Replication
/- A consumer-side contract. No solution hypothesis, no regularity input,
and an attained least natural alphabet size with explicit path quantifiers. -/
noncomputable section
namespace XL.NS.Audit
open Square PDE PDEFlow Real Set
set_option maxHeartbeats 1300000
variable {n : ℤ} {m e : ℕ} {ν I R T : ℝ} {w : Curve (PDE.Space n)} {x : PDE.Space n}

def admits (n : ℤ) (w : Curve (PDE.Space n)) (x : PDE.Space n) (δ h : ℝ) (k : ℕ) :=
  ∃ book : Fin k → ℝ → ℝ × ℝ, ∀ y, Readings n (w y 0) = Readings n (w x 0) ∧ dist y x ≤ δ →
    ∃ i, ∀ t ∈ Icc h (2*h),
      |moment inv (w y t) - (book i t).1| ≤ h^3 ∧ |moment unitW (w y t) - (book i t).2| ≤ h^3

def audited (m e : ℕ) (n : ℤ) (ν I : ℝ) (x : PDE.Space n) :=
  ∃ (T R : ℝ) (w : Curve (PDE.Space n)), 0 < T ∧ 0 < R ∧ HBound m x R T w ∧
   (∀ y, dist y x ≤ R → w y 0 = smooth n m I y ∧
      (∀ t ∈ Icc 0 T, RealField (w y t) ∧ w y t 0 = 0 ∧
       ∀ k, HasDerivWithinAt (fun s => w y s k)
        ((∑' p, (kernel p (k-p) : ℂ) * (w y t p*w y t (k-p))) -
          ((ν*energy k : ℝ):ℂ)*w y t k -
          (if k = (0,n) then (n:ℂ)/2 else 0) - (if k = -(0,n) then (n:ℂ)/2 else 0))
        (Icc 0 T) t) ∧
      (∀ v, v 0 = smooth n m I y → Bounded m T v → NS.D T v (fun t => rhs univ n ν (v t)) →
       EqOn (w y) v (Icc 0 T))) ∧
   ∃ l L ρ : ℝ, 0 < l ∧ 0 < L ∧ 0 < ρ ∧ ρ ≤ R ∧ 2*ρ ≤ T ∧
    ∀ δ h : ℝ, 0 < δ → δ ≤ ρ → 0 < h → h ≤ ρ →
     ∃ k : ℕ, IsLeast {j | admits n w x δ h j} k ∧
       l*(1+δ^2/h)^2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ L*(1+δ^e/h)^2

theorem extract (hm : 12 ≤ m) (hv : 0 < ν)
    (F : Flow w univ n ν T R x) (hb : HBound m x R T w)
    (init : ∀ y, dist y x ≤ R → w y 0 = smooth n m I y)
    (H : actual e n T R w x) : audited m e n ν I x := by
  classical
  refine ⟨T,R,w,F.time,F.radius,hb,?_,?_⟩
  · intro y hy
    refine ⟨init y hy,?_,?_⟩
    · intro t ht
      refine ⟨F.real y hy t ht,F.mean y hy t ht,?_⟩
      intro k
      have hh := F.ode y hy t ht k
      simp only [rhs,project,mem_univ,ite_true] at hh
      exact hh
    · intro v h0 hB hd
      obtain ⟨M,hM⟩ := hb
      exact PDEFlow.unique (by omega : 6 ≤ m) hv F.time.le (F.ode y hy) hd
        ⟨M,hM y hy⟩ hB ((init y hy).trans h0.symm)
  obtain ⟨_,l,L,ρ,_,hl,hL,hρ,hr,ht,H⟩ := H
  refine ⟨l,L,ρ,hl,hL,hρ,hr,ht,?_⟩
  intro δ h hp hd hq hh
  obtain ⟨_,low,K,hK,book,ok⟩ := H δ h hp hd hq hh
  have hex : ∃ k, admits n w x δ h k := ⟨K,book,ok⟩
  have hmin := Nat.find_spec hex
  refine ⟨Nat.find hex,⟨hmin,fun j hj => Nat.find_min' hex hj⟩,?_,?_⟩
  · obtain ⟨D,hD⟩ := hmin
    simpa only [Fintype.card_fin] using low D hD
  · exact (Nat.cast_le.mpr (Nat.find_min' hex (show admits n w x δ h K from ⟨book,ok⟩))).trans hK

theorem general (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν)
    (hx : (PDE.flow n hn m ν I hv).report x ∈ interior (range (PDE.flow n hn m ν I hv).report)) :
    audited m 1 n ν I x := by
  obtain ⟨_,_,_,F,hb,h0,_,H⟩ := PDEFlow.forecast hn hm hv x hx
  exact extract hm hv F hb h0 H

theorem sharpMinimum (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν) :
    ∃ z : Z sizes, z 3 = 0 ∧
     (PDE.flow n hn m ν 0 hv).report (center n z) ∈ interior (range (PDE.flow n hn m ν 0 hv).report) ∧
     audited m 2 n ν 0 (center n z) := by
  obtain ⟨z,hz,hi,_,_,_,F,hb,h0,_,H⟩ := PDEFlow.sharp n hn m hm ν hv
  exact ⟨z,hz,hi,extract hm hv F hb h0 H⟩
end XL.NS.Audit
end

-- Source module XLThreeRates
/- XL-D24/D25. The main statement is XL.Three.threeCenters.
   Also proves the boundary example oneMessage and the null-cone lemma
   nullProportional. The universal classification is a separate written proof. -/

/- Rectangular coding, including widths smaller than the forecast mesh -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

open Code
def Rect (p : Pair) (r s : ℝ) :=
  Icc (p.1-r) (p.1+r) ×ˢ Icc (p.2-s) (p.2+s)
def price (u v h : ℝ) := (1+u/h)*(1+v/h)
variable {B : Type} {S : Set B} {U : B → Pair} {Y : B → Path}
  {a v h L u w c : ℝ} {b : Path}

theorem narrow {z p q : ℝ} {r s : ℝ}
    (hp : z ∈ Icc (p-r) (p+r)) (hq : z ∈ Icc (q-s) (q+s)) :
    z ∈ Icc ((if r ≤ s then p else q) - min r s)
      ((if r ≤ s then p else q) + min r s) := by
  by_cases e : r ≤ s
  · simpa only [ite_eq_left e,min_eq_left e] using hp
  · simpa only [ite_eq_right e,min_eq_right (le_of_not_ge e)] using hq

theorem clipCost {g : ℝ} (_hg : 0 < g) (hh : 0 < h) (_hL : 0 < L)
    (hu : 0 < u) : (2*min (L*u) (g*h))*(1+u/h) ≤ (2*(L+g))*u := by
  let r := min (L*u) (g*h)
  have f : r*u/h ≤ g*u := by
    rw [div_le_iff₀ hh]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le).trans (le_of_eq (by ring))
  change 2*r*(1+u/h) ≤ _
  rw [mul_add,mul_one,←mul_div_assoc, mul_assoc, mul_div_assoc]
  linarith [show r ≤ L*u from min_le_left _ _]

theorem rectLower (hv : 0 < v) (hh : 0 < h) (hu : 0 < u) (hw : 0 < w) (hL : 0 < L)
    (lo : ENNReal.ofReal (c*u*w) ≤ volume (U '' S)) (ex : Expansion S Y U a v h b)
    (p : Pair) (bound : ∀ x ∈ S, U x ∈ Rect p (L*u) (L*w))
    {ι : Type} [Fintype ι] {D : ι → Path} (good : Reliable S Y h D) :
    c / (2*(L+gain a v))^2 * price u w h ≤ (Fintype.card ι : ℝ) := by
  let g := gain a v
  have hg : 0 < g := by unfold g gain; positivity
  let t := g*h
  let r := min (L*u) t
  let s := min (L*w) t
  have ht : 0 < t := by unfold t; positivity
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  let q := fun i => readout b a v h (D i h)
  let f := fun i => (if L*u ≤ t then p.1 else (q i).1, if L*w ≤ t then p.2 else (q i).2)
  have sub : U '' S ⊆ ⋃ i, Rect (f i) r s := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := good x hx
    have mem : h ∈ Icc h (2*h) := ⟨le_rfl,by linarith⟩
    have dec : U x ∈ box (q i) t := decode hv hh (ex x hx h mem) (hi h mem)
    exact mem_iUnion.mpr ⟨i,narrow (bound x hx).1 dec.1,narrow (bound x hx).2 dec.2⟩
  have size (i : ι) : volume (Rect (f i) r s) = ENNReal.ofReal ((2*r)*(2*s)) := by
    unfold Rect
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have H := (lo.trans (measure_mono sub)).trans (measure_iUnion_le _)
  rw [tsum_fintype] at H
  simp only [size,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)] at H
  have H1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
  have H2 := mul_le_mul (clipCost hg hh hL hu) (clipCost hg hh hL hw)
    (by positivity) (by positivity)
  change 2*r*(1+u/h)*(2*s*(1+w/h)) ≤ _ at H2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by change 0 < (2*(L+g))^2; positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos hu hw)
  change c * ((1+u/h)*(1+w/h)) * _ ≤ _ * (2*(L+g))^2 * _
  linarith only [mul_le_mul_of_nonneg_right H1 (show 0 ≤ (1+u/h)*(1+w/h) by positivity),
    mul_le_mul_of_nonneg_left H2 (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]
def overhead (L a v : ℝ) := 2+2*L*(4*(1+|a|+|v|))
theorem count (hh : 0 < h) (hL : 0 < L) (hu : 0 < u) (a v : ℝ) :
    (cells (L*u) (step a v h) : ℝ) ≤ overhead L a v * (1+u/h) := by
  let e := step a v h
  have he : 0 < e := by unfold e step; positivity
  have H : (cells (L*u) e : ℝ) ≤ 2+2*(L*u)/e := by
    unfold cells; push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(L*u)/e)]
  refine H.trans ?_
  let k := 2*L*(4*(1+|a|+|v|))
  have hk : 0 < k := by unfold k; positivity
  rw [show 2*(L*u)/e = k*(u/h) by unfold k e step; field_simp]
  change _ ≤ (2+k)*_
  linarith [show 0 ≤ u/h by positivity]

theorem rectUpper (hh : 0 < h) (hu : 0 < u) (hw : 0 < w) (hL : 0 < L)
    (ex : Expansion S Y U a v h b) (p : Pair)
    (bound : ∀ x ∈ S, U x ∈ Rect p (L*u) (L*w)) :
    ∃ k : ℕ, (k:ℝ) ≤ overhead L a v ^ 2 * price u w h ∧
      ∃ D : Fin k → Path, Reliable S Y h D := by
  let e := step a v h
  have he : 0 < e := by unfold e step; positivity
  let i := cells (L*u) e
  let j := cells (L*w) e
  let F : Fin i × Fin j → Path := fun ij =>
    path b a v (approx p.1 (L*u) e ij.1,approx p.2 (L*w) e ij.2)
  let eqv := Fintype.equivFin (Fin i × Fin j)
  refine ⟨Fintype.card (Fin i × Fin j),?_,F ∘ eqv.symm,fun x hx => ?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    refine (mul_le_mul (count hh hL hu a v) (count hh hL hw a v) (by positivity)
      (by unfold overhead; positivity)).trans ?_
    unfold price; exact le_of_eq (by ring)
  obtain ⟨⟨l,u'⟩,⟨s,t⟩⟩ := bound x hx
  obtain ⟨i,hi⟩ := mesh (x := (U x).1) (p := p.1) (r := L*u) he
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨j,hj⟩ := mesh (x := (U x).2) (p := p.2) (r := L*w) he
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  refine ⟨eqv (i,j),fun z hz => ?_⟩
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  have hw : close (path b a v (U x) z) (F (i,j) z) (h^3/2) :=
    pathError (w := (approx p.1 (L*u) e i,approx p.2 (L*w) e j)) hh hz hi hj
  have ha := ex x hx z hz
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add ha.1 hw.1).trans (by linarith)),
    (abs_sub_le _ _ _).trans ((add_le_add ha.2 hw.2).trans (by linarith))⟩
end XL.Three
end

/- Imaginary Fourier coefficients and cancellation -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

variable {n : ℤ} {m : ℕ} {ν : ℝ}
def dir : V := EuclideanSpace.single 1 1
def axis : E 2 := EuclideanSpace.single 1 1
theorem dirOne : ‖dir‖ = 1 := by simp [dir]
theorem axisOne : ‖axis‖ = 1 := by simp [axis]

theorem zeroBg (n : ℤ) (m : ℕ) : PDE.bg n m 0 0 = 0 := by
  funext p
  unfold PDE.bg posCoeff
  split_ifs <;> simp
theorem dirPairs : (pair 4 0 dir).re = 0 ∧ (pair 4 2 dir).re = 0 ∧ (pair 2 0 axis).re = 0 := by
  norm_num [pair,coord,dir,axis]
theorem rowIm {a b : CMap 4} (ha : (a dir).re = 0) (hb : (b dir).re = 0)
    (i j : ℤ) (p : Wave) : (row i j p a b dir).re = 0 := by
  unfold row; split_ifs <;> simp [ha,hb,reflect]

theorem mainIm (n : ℤ) (m : ℕ) (s t : ℝ) (p : Wave) :
    (ansatz n m 0 (s • dir) (t • dir) 0 p).re = 0 := by
  have ha := rowIm dirPairs.1 dirPairs.2.1 1 1 p
  have hb := rowIm (a:=-(reflect (pair 4 2))) (b:=reflect (pair 4 0))
    (by simp [reflect,dirPairs.2.1]) (by simp [reflect,dirPairs.1]) (n-1) 1 p
  simp only [ansatz,zeroBg,Pi.zero_apply,zero_add,Xmap,Ymap,map_smul,
    LinearMap.smul_apply,Complex.real_smul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,ha,hb,mul_zero,zero_mul,sub_zero,add_zero]
theorem vanish {a : Wave → ℂ} (ha : ∀ p, (a p).re = 0) : rawT a = 0 := by
  have h (p q r : Wave) : (a p*a q*a r).re = 0 := by simp [Complex.mul_re,Complex.mul_im,ha]
  simp [rawT,h]
theorem derReal {a : Wave → ℂ} (ha : ∀ p, (a p).re = 0) (p : Wave) :
    (PDE.derivative a p).im = 0 := by
  let f (q : Wave) : ℂ :=
    let r := -(p+q)
    ((energy r * (kernel p q + kernel q p) + energy p * kernel q r : ℝ) : ℂ) * a q * a r
  have h (q : Wave) : (f q).im = 0 := by simp [f,Complex.mul_im,Complex.mul_re,ha]
  have e : ∑' q, f q = ∑' q, ((f q).re:ℂ) := by
    apply tsum_congr; intro q; apply Complex.ext <;> simp [h]
  change (∑' q, f q).im = _
  rw [e,←Complex.ofReal_tsum,Complex.ofReal_im]
theorem vertZero {a : Wave → ℂ} (ha : ∀ p, (a p).re = 0) (i : J) (r : ℝ) :
    vert n a i (r • axis) = 0 := by
  let v : ℂ := √(shell n i) • pair 2 0 (r • axis)
  change (derivative a (0,height n i)*v + derivative a (-(0,height n i))*conj v).re = 0
  have h : v.re = 0 := by simp [v,Complex.real_smul,Complex.mul_re,dirPairs.2.2]
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,h,derReal ha,mul_zero,
    zero_mul,sub_zero,add_zero]
def sample (n : ℤ) (s t : ℝ) (z : J → ℝ) : PDE.Space n :=
  (s • dir,t • dir,fun i => z i • axis,0)
theorem output (hn : 3 ≤ n) (m : ℕ) (hv : 0 < ν) (s t : ℝ) (z : J → ℝ) :
    let M := PDE.flow n hn m ν 0 hv
    M.output (sample n s t z) =
      (1/2 - Square.D n * s*t, -2*ν*M.mom 3 (sample n s t z)) := by
  have H := mainIm n m s t
  apply Prod.ext
  
  · have zz (u : Z sizes) : zl (fun _ => 0) u = 0 := by simp [zl,LinearMap.zero_apply]
    simp only [Model.output,PDE.flow,zz]
    simp [sample,zeroBg,rawH,horizontal,crossH,
        real_inner_smul_left,real_inner_smul_right,dirOne]
    ring
  · change PDE.transfer n m ν 0 (s • dir) (t • dir) 0 (fun i => z i • axis) - _ = _
    simp only [PDE.flow,PDE.transfer,vanish H,zl,vertZero H,Finset.sum_const_zero]
    ring
end XL.Three
end

/- A smooth patch inside a common report -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

abbrev Param := ℝ × ℝ × ℝ
variable {n : ℤ} {m : ℕ} {ν : ℝ} {x : Param}
def goal (n : ℤ) := triReport (shell n 0) (shell n 1) (shell n 2)
def res (n : ℤ) (x : Param) : Report := fun i =>
  goal n i - ((2:ℝ)^i.val*x.1^2 + Square.B n ^i.val*x.2.1^2 + shell n 3 ^i.val*x.2.2)
def ok (n : ℤ) (x : Param) :=
  res n x ∈ PDE.region (shell n 0) (shell n 1) (shell n 2)
def zone (n : ℤ) := {x : Param | ok n x ∧ 0 < x.2.2}
def mags (n : ℤ) (x : Param) : J → ℝ :=
  ![√(lag (shell n 0) (shell n 1) (shell n 2) (res n x)),
    √(lag (shell n 1) (shell n 0) (shell n 2) (res n x)),
    √(lag (shell n 2) (shell n 0) (shell n 1) (res n x)), √(x.2.2)]
def patch (n : ℤ) (x : Param) := sample n x.1 x.2.1 (mags n x)
theorem axisSq (i : J) (t : ℝ) : ‖(show E (sizes i) from t • axis)‖^2 = t^2 := by
  change ‖t • axis‖^2 = _; simp [norm_smul,axisOne]
theorem realized (hn : 3 ≤ n) (m : ℕ) (hv : 0 < ν) (ho : ok n x) (hb : 0 ≤ x.2.2) :
    (PDE.flow n hn m ν 0 hv).report (patch n x) = goal n := by
  obtain ⟨ha,hb',hc⟩ := ho
  have hd := increasing hn
  funext j
  have eq := PDE.inverse hd.1 hd.2.1 (res n x) j
  conv_rhs at eq => unfold res
  simp only [Model.report,Model.mom,PDE.flow,patch,sample,zm,Fin.sum_univ_four]
  simp [axisSq,mags,norm_smul,dirOne,spectralSeries,Real.sq_sqrt ha.le,Real.sq_sqrt hb'.le,
    Real.sq_sqrt hc.le,Real.sq_sqrt hb]
  linarith only [eq]
theorem interiorGoal (hn : 3 ≤ n) (m : ℕ) (hv : 0 < ν) :
    goal n ∈ interior (range (PDE.flow n hn m ν 0 hv).report) := by
  have hd := increasing hn
  exact mem_interior.mpr ⟨_,fun u hu => ⟨_,realize hn m hv (fun _ => axis) (fun _ => axisOne) u hu⟩,
    openRegion _ _ _,triInside hd.1 hd.2.1⟩

theorem okOpen (n : ℤ) : IsOpen {x | ok n x} := by
  have h : Continuous (res n) := by unfold res; exact continuous_pi fun i => by fun_prop
  exact (openRegion _ _ _).preimage h

theorem localPatch (hx : x ∈ zone n) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ y, dist y x ≤ ρ →
      y ∈ zone n ∧ dist (patch n y) (patch n x) ≤ C*dist y x := by
  have hd (a b c : ℝ) : DifferentiableAt ℝ (fun y => lag a b c (res n y)) x := by
    unfold lag res; fun_prop
  obtain ⟨⟨ha,hb,hc⟩,hp⟩ := hx
  have dm : DifferentiableAt ℝ (mags n) x := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact (hd _ _ _).sqrt ha.ne'
    · exact (hd _ _ _).sqrt hb.ne'
    · exact (hd _ _ _).sqrt hc.ne'
    · exact (show DifferentiableAt ℝ (fun y : Param => y.2.2) x by fun_prop).sqrt hp.ne'
  have dz : DifferentiableAt ℝ (fun y => (fun i : J => mags n y i • axis)) x :=
    differentiableAt_pi.mpr (fun i => (differentiableAt_pi.mp dm i).smul (differentiableAt_const _))
  have dp : DifferentiableAt ℝ (patch n) x :=
    ((show DifferentiableAt ℝ (fun y : Param => y.1 • dir) x by fun_prop).prodMk
      ((show DifferentiableAt ℝ (fun y : Param => y.2.1 • dir) x by fun_prop).prodMk
       (dz.prodMk (differentiableAt_const (0 : Tail n)))))
  have op : IsOpen (zone n) :=
    (okOpen n).inter (isOpen_lt (continuous_const (y := (0:ℝ))) (show Continuous (fun y : Param => y.2.2) by fun_prop))
  obtain ⟨C,hC,H⟩ := dp.isBigO_sub.exists_pos
  obtain ⟨ρ,hρ,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (op.mem_nhds (show x ∈ zone n from ⟨⟨ha,hb,hc⟩,hp⟩)) H.bound)
  refine ⟨C,ρ,hC,hρ,fun y hy => ⟨(hh hy).1,?_⟩⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact (hh hy).2
end XL.Three
end

/- Two-scale lower areas -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

variable {n : ℤ} {m : ℕ} {ν : ℝ} {a b s t u : ℝ}
def gap (n : ℤ) := (shell n 3-shell n 0)*(shell n 3-shell n 1)*(shell n 3-shell n 2)
theorem gapPos (hn : 3 ≤ n) : 0 < gap n := by
  obtain ⟨h,i,j⟩ := increasing hn
  exact mul_pos (mul_pos (sub_pos.mpr (h.trans (i.trans j))) (sub_pos.mpr (i.trans j))) (sub_pos.mpr j)

theorem swing (hn : 3 ≤ n) (m : ℕ) (hv : 0 < ν)
    (h : (s,t,b) ∈ zone n) (h' : (s,t,b+u) ∈ zone n) :
    let M := PDE.flow n hn m ν 0 hv
    (M.output (patch n (s,t,b+u))).2 = (M.output (patch n (s,t,b))).2 - 2*ν*gap n*u := by
  let M := PDE.flow n hn m ν 0 hv
  let y := patch n (s,t,b)
  let z := patch n (s,t,b+u)
  have he : M.report z = M.report y := (realized hn m hv h'.1 h'.2.le).trans
    (realized hn m hv h.1 h.2.le).symm
  have H (w : ℝ) (hw : 0 < w) (j : ℕ) :
      extMom m j (patch n (s,t,w)) =
        2^j*s^2 + Square.B n ^j*t^2 + shell n 3 ^j*w := by
    simp [extMom,patch,sample,axisSq,mags,Real.sq_sqrt hw.le,spectralSeries,norm_smul,dirOne]
  have hQ : remainderQ m z - remainderQ m y = gap n*u := by
    unfold remainderQ z y
    simp only [H b h.2,H (b+u) h'.2,gap,coefA,coefB,coefC]
    ring
  have eq : M.mom 3 z - M.mom 3 y = gap n*u := by
    have e0 : M.mom 0 z = M.mom 0 y := congrFun he 0
    have e1 : M.mom 1 z = M.mom 1 y := congrFun he 1
    have e2 : M.mom 2 z = M.mom 2 y := congrFun he 2
    rw [eliminate hn m hv z,eliminate hn m hv y,e0,e1,e2] at hQ
    linarith only [hQ]
  change ((PDE.flow n hn m ν 0 hv).output (sample n s t (mags n (s,t,b+u)))).2 = _
  rw [output hn m hv]
  change -2*ν*M.mom 3 z = ((PDE.flow n hn m ν 0 hv).output (sample n s t (mags n (s,t,b)))).2 - _
  rw [output hn m hv,show M.mom 3 z = gap n*u+M.mom 3 y from sub_eq_iff_eq_add.mp eq]
  change _ = -2*ν*M.mom 3 y - _
  ring

def Thick (M : Model sizes (Tail n)) (x : PDE.Space n) (i j : ℕ) :=
  ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
    ENNReal.ofReal (c*δ^i*δ^j) ≤ volume (M.reachable x δ)
theorem first (hn : 3 ≤ n) (m : ℕ) (hv : 0 < ν) (s t b : ℝ) :
    ((PDE.flow n hn m ν 0 hv).output (patch n (s,t,b))).1 = 1/2 - Square.D n * s*t := by
  simp only [patch,output hn m hv]

theorem interval (v w r z : ℝ) (hw : 0 < w) (hz : z ∈ Icc (v-w*r) v) :
    ∃ t ∈ Icc (0:ℝ) r, v-w*t = z := by
  refine ⟨(v-z)/w,⟨div_nonneg (sub_nonneg.mpr hz.2) hw.le,(div_le_iff₀ hw).mpr
    (by linarith [hz.1])⟩,?_⟩
  field_simp; ring

theorem strip (hn : 3 ≤ n) (m : ℕ) (hv : 0 < ν) (hx : (a,0,b) ∈ zone n)
    {r δ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (near : ∀ t ∈ Icc (0:ℝ) r, ∀ u ∈ Icc (0:ℝ) r, (s,t,b+u) ∈ zone n ∧
       dist (patch n (s,t,b+u)) (patch n (a,0,b)) ≤ δ) :
    ENNReal.ofReal ((2*ν*gap n*r)*(Square.D n*s*r)) ≤
      volume ((PDE.flow n hn m ν 0 hv).reachable (patch n (a,0,b)) δ) := by
  let M := PDE.flow n hn m ν 0 hv
  have hD := posD hn
  have hg := gapPos hn
  have e : Square.D n*s*r = 1/2 - (1/2 - Square.D n*s*r) := by ring
  rw [e]
  apply slices (by positivity)
  intro x hx'
  obtain ⟨t,ht,et⟩ := interval _ (Square.D n*s) r x (by positivity) hx'
  let p := (M.output (patch n (s,t,b))).2
  have h0 := (near t ht 0 (left_mem_Icc.mpr hr.le)).1
  rw [add_zero] at h0
  refine ⟨p-2*ν*gap n*r,p,by linarith,?_⟩
  intro y hy
  obtain ⟨u,hu,eu⟩ := interval p (2*ν*gap n) r y (by positivity) hy
  obtain ⟨hz,hd⟩ := near t ht u hu
  refine ⟨patch n (s,t,b+u),⟨(realized hn m hv hz.1 hz.2.le).trans
    (realized hn m hv hx.1 hx.2.le).symm,hd⟩,?_⟩
  exact Prod.ext ((first hn m hv s t _).trans et) ((swing hn m hv h0 hz).trans eu)


theorem thick (hn : 3 ≤ n) (m : ℕ) (hv : 0 < ν) (hx : (a,0,b) ∈ zone n)
    (ha : 0 ≤ a) :
    Thick (PDE.flow n hn m ν 0 hv) (patch n (a,0,b)) (if a = 0 then 2 else 1) 1 := by
  obtain ⟨C,ρ,hC,hρ,H⟩ := localPatch hx
  have hD := posD hn
  have hg := gapPos hn
  let k := 1/(C+1)
  have hk : 0 < k := by unfold k; positivity
  have hw : k ≤ 1 := (div_le_one (by linarith : 0 < C+1)).mpr (by linarith)
  have hc : C*k ≤ 1 := by unfold k; rw [←div_eq_mul_one_div,div_le_one (by positivity)]; linarith
  let c := 2*ν*gap n * Square.D n * k^2
  have cp : 0 < c := by unfold c; positivity
  refine ⟨if a = 0 then c*k else c*a,ρ,?_,hρ,?_⟩
  · split
    · positivity
    · rename_i h; exact mul_pos cp (lt_of_le_of_ne ha (Ne.symm h))
  intro δ hd hl
  let r := k*δ
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ δ := mul_le_of_le_one_left hd.le hw
  let s := if a = 0 then r else a
  have hs : 0 < s := by unfold s; split <;> first | assumption | exact lt_of_le_of_ne ha (Ne.symm (by assumption))
  have ne : dist s a ≤ r := by
    by_cases e : a = 0
    · simp [s,e,abs_of_pos hr]
    · simp [s,e,hr.le]
  have near (t : ℝ) (ht : t ∈ Icc 0 r) (u : ℝ) (hu : u ∈ Icc 0 r) :
      (s,t,b+u) ∈ zone n ∧ dist (patch n (s,t,b+u)) (patch n (a,0,b)) ≤ δ := by
    have nd : dist (s,t,b+u) (a,(0:ℝ),b) ≤ r := by
      simp only [Prod.dist_eq,max_le_iff]
      exact ⟨ne,by simpa [Real.dist_eq,abs_of_nonneg ht.1] using ht.2,
        by simpa [Real.dist_eq,abs_of_nonneg hu.1] using hu.2⟩
    obtain ⟨hz,hy⟩ := H _ (nd.trans (hr'.trans hl))
    refine ⟨hz,hy.trans ((mul_le_mul_of_nonneg_left nd hC.le).trans ?_)⟩
    unfold r; rw [←mul_assoc]; exact mul_le_of_le_one_left hd.le hc
  refine le_trans (le_of_eq ?_) (strip hn m hv hx hr hs near)
  congr 1
  unfold c s r
  split_ifs <;> ring

theorem twoParams (hn : 3 ≤ n) : ∃ t : ℝ, 0 < t ∧ (0,0,t) ∈ zone n ∧ (t,0,t) ∈ zone n := by
  have hd := increasing hn
  have h0 : (0 : Param) ∈ {x | ok n x} := by
    have e : res n 0 = goal n := by ext; simp [res]
    change ok n 0; unfold ok; rw [e]; exact triInside hd.1 hd.2.1
  obtain ⟨t,ht,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((okOpen n).mem_nhds h0)
  refine ⟨t,ht,⟨hh ?_,ht⟩,⟨hh ?_,ht⟩⟩ <;>
    simp [Metric.mem_closedBall,Prod.norm_def,ht.le,Real.norm_of_nonneg ht.le]
end XL.Three
end

/- From derivative bounds to least PDE message counts -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

open NS Code
variable {n : ℤ} {m i j : ℕ} {ν : ℝ} {x : PDE.Space n}
def Thin (M : Model sizes (Tail n)) (x : PDE.Space n) (i j : ℕ) :=
  ∃ (p : Pair) (L ρ : ℝ), 0 < L ∧ 0 < ρ ∧ ∀ δ, 0 < δ → δ ≤ ρ →
    M.reachable x δ ⊆ Rect p (L*δ^i) (L*δ^j)

def Profile (n : ℤ) (m : ℕ) (ν : ℝ) (x : PDE.Space n) (i j : ℕ) :=
  ∃ (T R : ℝ) (w : Curve (PDE.Space n)), Flow w univ n ν T R x ∧ HBound m x R T w ∧
    (∀ y, dist y x ≤ R → w y 0 = smooth n m 0 y) ∧ (∀ y, PDEFlow.Strong m (w y)) ∧
    ∃ l L ρ : ℝ, 0 < l ∧ 0 < L ∧ 0 < ρ ∧ ρ ≤ R ∧ 2*ρ ≤ T ∧
      ∀ δ h : ℝ, 0 < δ → δ ≤ ρ → 0 < h → h ≤ ρ →
        ∃ k : ℕ, IsLeast {k | Audit.admits n w x δ h k} k ∧
          l*price (δ^i) (δ^j) h ≤ (k:ℝ) ∧ (k:ℝ) ≤ L*price (δ^i) (δ^j) h

theorem transfer (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν)
    (lo : Thick (PDE.flow n hn m ν 0 hv) x i j)
    (up : Thin (PDE.flow n hn m ν 0 hv) x 1 1 → Thin (PDE.flow n hn m ν 0 hv) x i j) :
    Profile n m ν x i j := by
  classical
  let M := PDE.flow n hn m ν 0 hv
  obtain ⟨T,R,w,F,hb,h0,hs⟩ := PDEFlow.chartFlow hn hm hv 0 x
  obtain ⟨C,H⟩ := F.sobolev hm hb
  let s := liftFlow univ n ν w
  have ready : ∀ y, dist y x ≤ R → Ready M n 0 (s y) y :=
    fun y hy => smoothReady hn hm hv H.time (H.sol y hy) (h0 y hy)
  obtain ⟨p,L,r,hL,hr,bound⟩ := up (linearBox H hn (mem_univ _) (smoothLine n m 0) h0 (smoothI hn m 0) ready)
  obtain ⟨c,d,hc,hd,area⟩ := lo
  have hx := ready x (by simpa using F.radius.le)
  obtain ⟨b,hb',exp⟩ := expansion H hn (r := M.report) (U := M.output)
    (fun y h => (ready y h).1) (fun y h => (sameReport hx (ready y h)).mpr)
  let a := (n:ℝ)^2
  let v := 2*ν
  have vp : 0 < v := by unfold v; positivity
  let ρ := min R (min (T/2) (min b (min d r)))
  have ht := F.time
  have hp := F.radius
  have hg : 0 < gain a v := by unfold gain; positivity
  have hh : 0 < overhead L a v := by unfold overhead; positivity
  refine ⟨T,R,w,F,hb,h0,hs,c/(2*(L+gain a v))^2,(overhead L a v)^2,ρ,
    by positivity,by positivity,by unfold ρ; positivity,min_le_left _ _,?_,?_⟩
  · have h : ρ ≤ T/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  intro δ h hδ hd' he hh'
  obtain ⟨hR,_,eb,ed,er⟩ := (show δ ≤ R ∧ δ ≤ T/2 ∧ δ ≤ b ∧ δ ≤ d ∧ δ ≤ r by
    simpa only [ρ,le_min_iff] using hd')
  have eh : h ≤ b := (hh'.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs' : alternatives n s x δ = fiber M.report x δ := by
    ext y
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨(sameReport hx (ready y (h2.trans hR))).mp h1,h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(sameReport hx (ready y (h2.trans hR))).mpr h1,h2⟩
  have rel (k : ℕ) : Audit.admits n w x δ h k ↔
      ∃ D : Fin k → Path, Reliable (fiber M.report x δ) (NS.forecast s) h D := by
    rw [←hs']; rfl
  have E := exp δ h eb he eh
  have bo : ∀ y ∈ fiber M.report x δ, M.output y ∈ Rect p (L*δ^i) (L*δ^j) :=
    fun y hy => bound δ hδ er ⟨y,hy,rfl⟩
  obtain ⟨K,hK,book,ok⟩ := rectUpper he (by positivity) (by positivity) hL E p bo
  have good := (rel K).mpr ⟨book,ok⟩
  have hex : ∃ k, Audit.admits n w x δ h k := ⟨K,good⟩
  have hmin := Nat.find_spec hex
  refine ⟨Nat.find hex,⟨hmin,fun k hk => Nat.find_min' hex hk⟩,?_,?_⟩
  · obtain ⟨D,hD⟩ := (rel _).mp hmin
    have H' := rectLower vp he (pow_pos hδ i) (pow_pos hδ j) hL (area δ hδ ed) E p bo hD
    rw [Fintype.card_fin] at H'
    exact H'
  · exact (Nat.cast_le.mpr (Nat.find_min' hex good)).trans hK

theorem mixedBox (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν) (z : Z sizes) :
    let M := PDE.flow n hn m ν 0 hv
    Thin M (center n z) 1 1 → Thin M (center n z) 2 1 := by
  intro M h
  obtain ⟨a,ha,ha'⟩ := smallH n hm z
  obtain ⟨p,L,r,hL,hr,bound⟩ := h
  refine ⟨(1/2,p.2),a+L,min r 1,by positivity,by positivity,?_⟩
  rintro δ hδ hd _ ⟨y,⟨he,hy⟩,rfl⟩
  have hh := ha' δ hδ (hd.trans (min_le_right ..)) y hy
  rw [Real.norm_eq_abs] at hh
  have eq : (M.output y).1 = 1/2+injection m y := by
    simp only [M,PDE.flow,Model.output,horizontal,injection,zl,LinearMap.zero_apply,Finset.sum_const_zero]
    ring
  obtain ⟨hl,hu⟩ := (bound δ hδ (hd.trans (min_le_left ..)) ⟨y,⟨he,hy⟩,rfl⟩).2
  refine ⟨?_,?_⟩
  · change 1/2 - _ ≤ (M.output y).1 ∧ (M.output y).1 ≤ 1/2 + _
    rw [eq]; constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,mul_pos hL (sq_pos_of_pos hδ)]
  · change p.2 - _ ≤ (M.output y).2 ∧ (M.output y).2 ≤ p.2 + _
    constructor <;> linarith [mul_nonneg ha hδ.le]
end XL.Three
end

/- Three different centers with identical physical observations -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

open NS
theorem physical {n : ℤ} {m : ℕ} {ν : ℝ} (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν)
    (x : PDE.Space n) (hx : (PDE.flow n hn m ν 0 hv).report x = goal n) :
    Readings n (smooth n m 0 x) = (0,goal n 0,goal n 1,goal n 2) := by
  obtain ⟨T,R,w,F,hb,h0,_⟩ := PDEFlow.chartFlow hn hm hv 0 x
  obtain ⟨_,H⟩ := F.sobolev hm hb
  have hd : dist x x ≤ R := by simpa using F.radius.le
  have e := (smoothReady hn hm hv H.time (H.sol x hd) (h0 x hd)).2
  rw [← h0 x hd]
  rw [← hx]
  norm_num at e
  exact e

theorem threeCenters (n : ℤ) (hn : 3 ≤ n) (m : ℕ) (hm : 12 ≤ m) (ν : ℝ) (hv : 0 < ν) :
    let M := PDE.flow n hn m ν 0 hv
    let obs := fun x => Readings n (smooth n m 0 x)
    ∃ x y z : PDE.Space n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      M.report x = goal n ∧ M.report y = goal n ∧ M.report z = goal n ∧
      goal n ∈ interior (range M.report) ∧ obs x = obs y ∧ obs y = obs z ∧
      Profile n m ν x 2 2 ∧ Profile n m ν y 2 1 ∧ Profile n m ν z 1 1 := by
  intro M obs
  let Z0 := synth (fun _ => axis) (shell n 0) (shell n 1) (shell n 2) (goal n)
  have he : Z0 3 = 0 := by simp [Z0,synth]; change (0:ℝ) • axis = 0; exact zero_smul .. 
  let x := center n Z0
  obtain ⟨t,ht,hy,hz⟩ := twoParams hn
  let y := patch n (0,0,t)
  let z := patch n (t,0,t)
  have hd := increasing hn
  have ex : M.report x = goal n :=
    realize hn m hv (fun _ => axis) (fun _ => axisOne) (goal n) (triInside hd.1 hd.2.1)
  have ey : M.report y = goal n := realized hn m hv hy.1 hy.2.le
  have ez : M.report z = goal n := realized hn m hv hz.1 hz.2.le
  have hi := interiorGoal hn m hv
  have oz : ‖z.1‖ = t := by simp [z,patch,sample,norm_smul,dirOne,abs_of_pos ht]
  refine ⟨x,y,z,?_,?_,?_,ex,ey,ez,hi,(physical hn hm hv x ex).trans (physical hn hm hv y ey).symm,
    (physical hn hm hv y ey).trans (physical hn hm hv z ez).symm,?_,?_,?_⟩
  · intro e
    have d := congrArg (fun u : PDE.Space n => ‖u.2.2.1 3‖^2) e
    change ‖Z0 3‖^2 = ‖mags n (0,0,t) 3 • axis‖^2 at d
    simp [he,mags,norm_smul,axisOne,Real.sq_sqrt ht.le] at d
    exact ht.ne d
  · intro e; rw [← e] at oz; simp [x,PDE.center] at oz; exact ht.ne oz
  · intro e; rw [← e] at oz; simp [y,patch,sample] at oz; exact ht.ne oz
  · apply transfer hn hm hv
    · obtain ⟨c,r,hc,hr,H⟩ := quarticSobolev n hn m hm ν 0 hv x (ex.symm ▸ hi)
      refine ⟨c,r,hc,hr,fun δ hp h => ?_⟩
      rw [show c*δ^2*δ^2=c*δ^4 by ring]
      exact H δ hp h
    · intro _
      obtain ⟨p,L,hL,H⟩ := PDE.pdeBox hn hm hv Z0 he
      exact ⟨p,L,1,hL,zero_lt_one,H⟩
  · apply transfer hn hm hv
    · simpa only [ite_true] using thick hn m hv hy le_rfl
    · have eq : y = center n (fun i => mags n (0,0,t) i • axis) := by simp [y,patch,sample,PDE.center]
      rw [eq]
      exact mixedBox hn hm hv _
  · apply transfer hn hm hv _ id
    simpa only [ite_eq_right ht.ne'] using thick hn m hv hz ht.le
end XL.Three
end

/- Rigidity of an indefinite quadratic null cone -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

/-- Opposite signs on a plane force equal ratios for quadratics sharing the null lines. -/
theorem planeRatio {a b c d e f : ℝ} (ha : 0 < a) (hc : c < 0)
    (h : ∀ t : ℝ, a + 2*b*t + c*t^2 = 0 → d + 2*e*t + f*t^2 = 0) : d*c = f*a := by
  let s := √(b^2-a*c)
  have disc : 0 < b^2-a*c := sub_pos.mpr ((mul_neg_of_pos_of_neg ha hc).trans_le (sq_nonneg _))
  have hs : 0 < s := Real.sqrt_pos.mpr disc
  have eq : s^2 = b^2-a*c := Real.sq_sqrt disc.le
  let p := (-b+s)/c
  let q := (-b-s)/c
  have ne : p ≠ q := by
    intro he
    have := (div_left_inj₀ hc.ne).mp he
    linarith
  have red (t : ℝ) (ht : a + 2*b*t + c*t^2 = 0) :
      (d*c-f*a) + (2*e*c-2*b*f)*t = 0 := by
    linear_combination c * h t ht - f * ht
  have hp := red p (by unfold p; field_simp [hc.ne]; nlinarith)
  have hq := red q (by unfold q; field_simp [hc.ne]; nlinarith)
  have hh : (2*e*c-2*b*f)*(p-q) = 0 := by linear_combination hp - hq
  rw [((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr ne))] at hp
  linarith

theorem nullProportional {V : Type} [AddCommGroup V] [Module ℝ V]
    (G Q : V → ℝ)
    (quad : ∀ x y, ∃ b e : ℝ, ∀ t : ℝ,
      G (x+t • y) = G x+2*b*t+G y*t^2 ∧ Q (x+t • y) = Q x+2*e*t+Q y*t^2)
    (pos : ∃ u, 0 < G u) (neg : ∃ v, G v < 0)
    (hz : ∀ w, G w = 0 → Q w = 0) : ∃ k : ℝ, ∀ x, Q x = k*G x := by
  obtain ⟨u,hu⟩ := pos
  obtain ⟨v,hv⟩ := neg
  have ratio (x y : V) (hx : 0 < G x) (hy : G y < 0) : Q x * G y = Q y * G x := by
    obtain ⟨b,e,H⟩ := quad x y
    apply planeRatio (b:=b) (e:=e) hx hy
    intro t ht
    rw [← (H t).2]
    exact hz _ ((H t).1.trans ht)
  refine ⟨Q v / G v,fun x => ?_⟩
  rcases lt_trichotomy (G x) 0 with h|h|h
  · have eq : Q v / G v = Q u / G u := (div_eq_div_iff hv.ne hu.ne').mpr (ratio u v hu hv).symm
    rw [eq,div_mul_eq_mul_div,eq_div_iff hu.ne']
    exact (ratio u x hu h).symm
  · rw [hz x h,h,mul_zero]
  · rw [div_mul_eq_mul_div,eq_div_iff hv.ne]
    exact ratio x v h hv
end XL.Three
end

/- Zero residual energy and the one-message exception -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

open NS
variable {n : ℤ} {m : ℕ} {ν : ℝ}

theorem isolated (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν)
    (x : PDE.Space n) (hx : (PDE.flow n hn m ν 0 hv).report x =
      (PDE.flow n hn m ν 0 hv).report 0) : x = 0 := by
  have eq := congrFun hx 0
  have hz : spectralSeries (weights n m) 0 0 = 0 := by simp [spectralSeries]
  have e : ‖x.1‖^2 + ‖x.2.1‖^2 + (∑ i, ‖x.2.2.1 i‖^2) +
      spectralSeries (weights n m) 0 x.2.2.2 = 0 := by
    simpa [Model.report,Model.mom,PDE.flow,zm,hz] using eq
  have pos (i : Idx n) : 0 < weights n m 0 i := by
    have hl : 0 ≤ node n i := by
      cases i with
      | none => exact sq_nonneg _
      | some a => simp only [node,energy]; positivity
    unfold weights; positivity
  have ht := weightedSum (PDE.valid n hm) x.2.2.2 0 (by decide)
  have nn (i : Idx n) : 0 ≤ weights n m 0 i * ‖x.2.2.2 i‖^2 :=
    mul_nonneg (pos i).le (sq_nonneg _)
  have h : 0 ≤ spectralSeries (weights n m) 0 x.2.2.2 := tsum_nonneg nn
  have g : 0 ≤ ∑ i, ‖x.2.2.1 i‖^2 := by positivity
  have a : x.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.2.1‖])
  have b : x.2.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.1‖])
  rw [a,b,norm_zero] at e
  have c : x.2.2.1 = 0 := by
    funext j
    have l : ‖x.2.2.1 j‖^2 ≤ ∑ i, ‖x.2.2.1 i‖^2 :=
      Finset.single_le_sum (f:=fun i => ‖x.2.2.1 i‖^2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
    change x.2.2.1 j = 0
    exact norm_eq_zero.mp (by nlinarith)
  have d : x.2.2.2 = 0 := by
    ext i
    have l := ht.summable.le_tsum i (fun j _ => nn j)
    change _ ≤ spectralSeries (weights n m) 0 x.2.2.2 at l
    change x.2.2.2 i = 0
    by_contra hn'
    have hh := mul_pos (pos i) (sq_pos_of_pos (norm_pos_iff.mpr hn'))
    linarith
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

theorem oneMessage (hn : 3 ≤ n) (hm : 12 ≤ m) (hv : 0 < ν) :
    ∃ (T R : ℝ) (w : Curve (PDE.Space n)), Flow w univ n ν T R 0 ∧ HBound m 0 R T w ∧
      (∀ y, dist y 0 ≤ R → w y 0 = smooth n m 0 y) ∧ (∀ y, PDEFlow.Strong m (w y)) ∧
      ∀ δ h : ℝ, 0 < δ → δ ≤ R → 0 < h → 2*h ≤ T →
        IsLeast {k | Audit.admits n w 0 δ h k} 1 := by
  obtain ⟨T,R,w,F,hb,h0,hs⟩ := PDEFlow.chartFlow hn hm hv 0 0
  obtain ⟨_,H⟩ := F.sobolev hm hb
  have hz : dist (0 : PDE.Space n) 0 ≤ R := by simpa using F.radius.le
  have hx := smoothReady hn hm hv H.time (H.sol 0 hz) (h0 0 hz)
  refine ⟨T,R,w,F,hb,h0,hs,?_⟩
  intro δ h hp hd hh _
  constructor
  · refine ⟨fun _ => Target w 0,?_⟩
    rintro y ⟨eq,hy⟩
    have hr := hy.trans hd
    have he := (sameReport hx (smoothReady hn hm hv H.time (H.sol y hr) (h0 y hr))).mp eq
    rw [isolated hn hm hv y he]
    exact ⟨0,fun _ _ => by simp [Target,show 0 ≤ h^3 by positivity]⟩
  · rintro k ⟨_,Hk⟩
    obtain ⟨i,_⟩ := Hk 0 ⟨rfl,by simpa using hp.le⟩
    exact Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
end XL.Three
end

/- Fourier pair, triad and cubic obstructions -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

def drift (p q : Wave) := kernel p q + kernel q p
def triad (p q r : Wave) := energy r*drift p q + energy p*drift q r + energy q*drift r p

theorem crossing : triad (0,1) (2,0) (-2,-1) = 6/5 := by
  norm_num [triad,drift,kernel,det,energy]

theorem horizontalPair {n : ℤ} (hn : 3 ≤ n) :
    drift (2,0) (-2,n) < 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  norm_num [drift,kernel,det,energy]
  field_simp
  nlinarith [pow_pos hp 3]

theorem highPairs {n j : ℤ} (hn : 3 ≤ n) (hj : 0 < j) :
    drift (j,1) (-j,n-1) < 0 := by
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hm : 0 < (n:ℝ)-1 := by linarith
  norm_num [drift,kernel,det,energy]
  field_simp
  nlinarith [show 0 < (j:ℝ)*n^2*(n-2) by
    have hu : 0 < (n:ℝ)-2 := by linarith
    have hv : 0 < (n:ℝ) := by linarith
    positivity]

/-- A nonzero leading cubic term cannot be removed on even four distinct shells. -/
theorem cubicBarrier {a b c d : ℝ} (hd : d ≠ 0) {x y z w : ℝ}
    (h1 : x < y) (h2 : y < z) (h3 : z < w) :
    let P := fun t : ℝ => a + b*t + c*t^2 + d*t^3
    ¬(P x = 0 ∧ P y = 0 ∧ P z = 0 ∧ P w = 0) := by
  intro P
  rintro ⟨hx,hy,hz,hw⟩
  have slope (s t : ℝ) (hst : s < t) (hs : P s = 0) (ht : P t = 0) :
      b+c*(s+t)+d*(s*s+s*t+t*t) = 0 := by
    apply (mul_eq_zero.mp (show (s-t)*(b+c*(s+t)+d*(s*s+s*t+t*t)) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hst.ne)
    unfold P at hs ht
    linear_combination hs - ht
  have diff (s t : ℝ) (h : x < s) (h' : s < t) (hs : P s = 0) (ht : P t = 0) :
      c+d*(x+s+t) = 0 := by
    apply (mul_eq_zero.mp (show (s-t)*(c+d*(x+s+t)) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr h'.ne)
    linear_combination slope x s h hx hs - slope x t (h.trans h') hx ht
  apply mul_ne_zero hd (sub_ne_zero.mpr h3.ne)
  linear_combination diff y z h1 h2 hy hz - diff y w h1 (h2.trans h3) hy hw
end XL.Three
end

/- Boundary triad identity and the adjacent shells 5 and 8 -/
noncomputable section
namespace XL.Three
open Square PDE Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000

theorem factorTriad (p q : Wave) (hp : 0 < energy p) (hq : 0 < energy q)
    (hr : 0 < energy (-(p+q))) :
    let r := -(p+q)
    triad p q r = drift p q * ((energy r-energy p)*(energy r-energy q)/energy r) := by
  intro r
  have ha : det q p = -det p q := by unfold det; ring
  have hb : det q r = det p q := by simp [r,det]; ring
  have hc : det r q = -det p q := by simp [r,det]; ring
  have hd : det r p = det p q := by simp [r,det]; ring
  have he : det p r = -det p q := by simp [r,det]; ring
  have hf : 0 < energy r := hr
  simp only [triad,drift,kernel,ha,hb,hc,hd,he]
  field_simp
  ring

theorem boundaryTrigger :
    energy (2,1) = 5 ∧ energy (-2,2) = 8 ∧
    ((2,1) : Wave) + (-2,2) = force 3 ∧ -drift (2,1) (-2,2)/3 = 3/20 := by
  norm_num [energy,force,drift,kernel,det,Prod.ext_iff]

theorem adjacent (p : Wave) : ¬ (5 < energy p ∧ energy p < 8) := by
  rintro ⟨hl,hu⟩
  rcases p with ⟨a,b⟩
  simp only [energy] at hl hu
  have h1 : (5:ℤ) < a^2+b^2 := by exact_mod_cast hl
  have h2 : a^2+b^2 < 8 := by exact_mod_cast hu
  have bd (x : ℤ) (hx : x^2 < 8) : -2 ≤ x ∧ x ≤ 2 := by
    constructor
    · by_contra! h
      nlinarith [show x ≤ -3 by omega]
    · by_contra! h
      nlinarith [show 3 ≤ x by omega]
  obtain ⟨ha,ha2⟩ := bd a (by nlinarith [sq_nonneg b])
  obtain ⟨hb,hb2⟩ := bd b (by nlinarith [sq_nonneg a])
  interval_cases a <;> interval_cases b <;> (first | solve | norm_num at h1 | norm_num at h2)
end XL.Three
end

-- Source module Balance
noncomputable section
namespace Balance
open Set

/-- Order-independent summation permits retaining the partial convolution. -/
theorem reuse {ι : Type} (s : Finset ι) (x : ι → ℝ) (left right : ℝ) :
    (∑ i ∈ s, x i) + left + right = left + (∑ i ∈ s, x i) + right := by ring

theorem grouped {X Y R C A : ℝ} (h : |X| ≤ R) (k : |X| ≤ C) (m : |Y| ≤ A) :
    |X + Y| ≤ min R C + A :=
  (abs_add_le X Y).trans (add_le_add (le_min h k) m)

theorem anyPolicy {T : Type} (choose : T) (bound prediction : T → ℝ) (x ε : ℝ)
    (valid : ∀ t, |x-prediction t| ≤ bound t) (gate : bound choose ≤ ε) :
    |x-prediction choose| ≤ ε := (valid choose).trans gate

/-- Primitive for the Gram weights used by direct scalar integration. -/
theorem primitive (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun s : ℝ => c / ((n:ℝ)+1) * s^(n+1)) (c*x^n) x := by
  have h := ((hasDerivAt_id' x).fun_pow (n+1)).const_mul (c / ((n:ℝ)+1))
  convert h using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

theorem gramPrimitive {ι : Type} (s : Finset ι) (n : ι → ℕ) (u v : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i ∈ s, ∑ j ∈ s,
      (u i * v j) / (((n i+n j : ℕ):ℝ)+1) * t^(n i+n j+1))
      ((∑ i ∈ s, u i * x^(n i)) * (∑ j ∈ s, v j * x^(n j))) x := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  convert primitive (n i+n j) (u i*v j) x using 1
  rw [pow_add]
  ring

theorem massSquare (b c s : ℝ) (n : ℕ) :
    (c+b*s^n)^2 = c*c+2*c*b*s^n+b*b*s^(2*n) := by
  rw [mul_comm 2 n,pow_mul]
  ring

/-- The nondecreasing majorant remains bounded by its total exponent. -/
theorem powerReserve {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) {m n : ℕ} (a : m ≤ n) :
    s^n ≤ s^m := pow_le_pow_of_le_one h k a

theorem tailMass {ι : Type} (s : Finset ι) (p : ι → ℝ) (n : ι → ℕ)
    (d : ℕ) (a : ∀ i ∈ s, d ≤ n i) (hp : ∀ i ∈ s, 0 ≤ p i)
    {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ i ∈ s, p i*t^(n i+1) ≤ (∑ i ∈ s, p i)*t^(d+1) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (powerReserve ht h1 (Nat.succ_le_succ (a i hi))) (hp i hi)

/-- Abstract scalar observation error, without a final field reconstruction. -/
theorem integrate (X Y R x y r : ℝ → ℝ)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt X (x t) t)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt Y (y t) t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt R (r t) t)
    (debit : ∀ t ∈ Icc (0:ℝ) 1, |x t-y t| ≤ r t)
    (init : |X 0-Y 0| ≤ R 0) : |X 1-Y 1| ≤ R 1 := by
  have step (A B a b : ℝ → ℝ)
      (da : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt A (a t) t)
      (db : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt B (b t) t)
      (h : ∀ t ∈ Icc (0:ℝ) 1, a t-b t ≤ r t) (i : A 0-B 0 ≤ R 0) :
      A 1-B 1 ≤ R 1 := by
    let f := fun t => A t-B t-R t
    have D (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt f (a t-b t-r t) t := ((da t ht).sub (db t ht)).sub (hr t ht)
    have H : AntitoneOn f (Icc (0:ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht => (D t ht).continuousAt.continuousWithinAt)
        (fun t ht => (D t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(D t (interior_subset ht)).deriv]
      exact sub_nonpos.mpr (h t (interior_subset ht))
    have z := H (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    dsimp [f] at z
    linarith
  apply abs_le.mpr
  constructor
  · have z := step Y X y x hy hx (fun t ht => by linarith [(abs_le.mp (debit t ht)).1])
      (by linarith [(abs_le.mp init).1])
    linarith
  · exact step X Y x y hx hy (fun t ht => (abs_le.mp (debit t ht)).2) (abs_le.mp init).2

theorem squareChange {u v b : ℝ} (h : |u-v| ≤ b) :
    |u^2-v^2| ≤ 2*|v| * b+b^2 := by
  have hb := (abs_nonneg _).trans h
  have a : |u-v|^2 ≤ b^2 := by nlinarith [abs_nonneg (u-v)]
  rw [show u^2-v^2 = 2*v*(u-v)+(u-v)^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) a

/-- Weighted three-mode interactions in a closed triad of squared lengths 1,4,5. -/
def flux (a b c : ℝ) : ℝ := 4 * (a*(-1/10*b*c)+4*b*(8/5*a*c)+5*c*(-3/2*a*b))
theorem triadInvariants (a b c : ℝ) :
    a*(-1/10*b*c)+b*(8/5*a*c)+c*(-3/2*a*b) = 0 ∧
    a*(-1/10*b*c)+b*(8/5*a*c)/4+c*(-3/2*a*b)/5 = 0 := by
  constructor <;> ring

theorem triadGap (a b c ν : ℝ) :
    -ν*(flux a b c - flux a b (-c)) = 48/5*ν*a*b*c := by
  unfold flux
  ring

theorem identicalReport (a b c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    f (a^2) (b^2) (c^2) = f (a^2) (b^2) ((-c)^2) := by rw [neg_sq]

theorem twoPoint {x y z ε : ℝ} (a : |x-z| ≤ ε) (b : |y-z| ≤ ε) :
    |x-y| ≤ 2*ε := by linarith [abs_sub_le x z y,abs_sub_comm z y]

theorem concreteGap {x y : ℝ} (hx : 6.71208 ≤ x) (hy : y ≤ 6.70718) :
    ∀ z : ℝ, 0.00245 ≤ max |x-z| |y-z| := by
  intro z
  have h := twoPoint (x:=x) (y:=y) (z:=z)
    (le_max_left |x-z| |y-z|) (le_max_right |x-z| |y-z|)
  linarith [le_abs_self (x-y)]

/-- Weighted change of the dissipative observable in velocity coordinates.
For enstrophy use h_i = lambda_i ^ 2. -/
theorem dissipationChange {ι : Type} (s : Finset ι) (v e h : ι → ℝ)
    (L b M : ℝ) (hl : 0 ≤ L) (hb : 0 ≤ b) (hm : 0 ≤ M)
    (w : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ M)
    (ne : ∑ i ∈ s, e i ^ 2 ≤ b^2) (nv : ∑ i ∈ s, (h i*v i)^2 ≤ L^2) :
    |∑ i ∈ s, h i * ((v i+e i)^2-(v i)^2)| ≤ 2*L*b+M*b^2 := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => h i*v i) e
  have t : |∑ i ∈ s, h i*v i*e i| ≤ L*b := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs,mul_pow]
    exact H.trans (mul_le_mul nv ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))
  have g : |∑ i ∈ s, h i*(e i)^2| ≤ M*b^2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i hi =>
      mul_nonneg (w i hi).1 (sq_nonneg _)))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ne hm)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (w i hi).2 (sq_nonneg _)
  have eq : ∑ i ∈ s, h i*((v i+e i)^2-(v i)^2) =
      2 * (∑ i ∈ s, h i*v i*e i) + ∑ i ∈ s, h i*(e i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ g)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left t (by norm_num)

theorem forceDebit (f d F ν L b M : ℝ) (hu : 0 ≤ ν)
    (hf : |f| ≤ F*b) (hd : |d| ≤ 2*L*b+M*b^2) :
    |f - ν*d| ≤ F*b+ν*(2*L*b+M*b^2) := by
  refine (abs_sub _ _).trans (add_le_add hf ?_)
  rw [abs_mul,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left hd hu


end Balance
end

-- Source module Flux
noncomputable section
namespace Flux
open Set

def numerator (A B C : ℝ) :=
  A*A*(B-C) + B*B*(C-A) + C*C*(A-B)

theorem alternating (A B C : ℝ) :
    numerator A B C = (A-B)*(B-C)*(A-C) := by
  unfold numerator
  ring

theorem contraction (A B C : ℝ) (a : A ≠ 0) (b : B ≠ 0) (c : C ≠ 0) :
    A*(1/C-1/B)+B*(1/A-1/C)+C*(1/B-1/A) =
    numerator A B C / (A*B*C) := by
  unfold numerator
  field_simp

def transfer (A B C cross product : ℝ) :=
  4 * cross * product * (numerator A B C / (A*B*C))

theorem active (A B C x p : ℝ) (a : A ≠ 0) (b : B ≠ 0) (c : C ≠ 0)
    (hx : x ≠ 0) (hp : p ≠ 0) (ab : A ≠ B) (bc : B ≠ C) (ac : A ≠ C) :
    transfer A B C x p ≠ 0 := by
  unfold transfer
  rw [alternating]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hp)
    (div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab)
      (sub_ne_zero.mpr bc)) (sub_ne_zero.mpr ac)) (mul_ne_zero (mul_ne_zero a b) c))

def curvature (ν Q F T : ℝ) := 2*ν^2*Q - 4*F - ν*T

theorem signedDifference (ν Q F T : ℝ) :
    curvature ν Q F T - curvature ν Q F (-T) = -2*ν*T := by
  unfold curvature
  ring

theorem necessary {ι : Type} (s : Finset ι) (i : ι) [DecidableEq ι] (ν Q F : ℝ)
    (p : ι → ℝ) (hv : ν ≠ 0) (hp : p i ≠ 0)
    (decode : (ι → ℝ) → ℝ)
    (locality : ∀ a b, (∀ j ∈ s, a j = b j) → decode a = decode b)
    (exactOnPairs : ∀ x : ℝ, (x = 1 ∨ x = -1) → decode (fun j => if j = i then x else 0) =
      curvature ν Q F (p i*x)) : i ∈ s := by
  classical
  by_contra hn
  have H := locality (fun j => if j = i then (1:ℝ) else 0)
    (fun j => if j = i then (-1:ℝ) else 0) (by
      intro j hj
      have ne : j ≠ i := fun e => hn (e ▸ hj)
      simp [ne])
  rw [exactOnPairs 1 (Or.inl rfl),exactOnPairs (-1) (Or.inr rfl),mul_one,mul_neg_one] at H
  have e := signedDifference ν Q F (p i)
  rw [H, sub_self] at e
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) hv) hp) e.symm

theorem oneAggregate {ι : Type} (s : Finset ι) (p x y : ι → ℝ) (ν Q F : ℝ)
    (h : ∑ i ∈ s, p i*x i = ∑ i ∈ s, p i*y i) :
    curvature ν Q F (∑ i ∈ s, p i*x i) = curvature ν Q F (∑ i ∈ s, p i*y i) :=
  congrArg (curvature ν Q F) h

def D (a b s : ℝ) := 1-a*s-b*s^2

theorem monotoneDen {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : 0 ≤ t) :
    D a b t ≤ D a b (s*t) := by
  have h := mul_le_of_le_one_left ht h1
  have e := mul_nonneg hs ht
  have q : (s*t)^2 ≤ t^2 := by nlinarith
  unfold D
  linarith [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left q hb]

theorem positiveDen {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b < 1) (hs : s ∈ Icc (0:ℝ) 1) : 0 < D a b s := by
  have z := monotoneDen ha hb hs.1 hs.2 (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_one] at z
  exact lt_of_lt_of_le (by unfold D; linarith) z

theorem momentBound {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b < 1) (hs : s ∈ Icc (0:ℝ) 1) (m : ℕ) (G : ℝ → ℝ)
    (hz : G 0 = 0)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt G (t^m / D a b t) t) :
    |G s| ≤ s^(m+1)*G 1 := by
  have st (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : s*t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
  have res := Balance.integrate (fun t => G (s*t)) (fun _ => 0)
    (fun t => s^(m+1)*G t) (fun t => ((s*t)^m / D a b (s*t))*s)
    (fun _ => 0) (fun t => s^(m+1)*(t^m / D a b t))
    (fun t ht => (hg (s*t) (st t ht)).comp t (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul s))
    (fun t _ => hasDerivAt_const t (0:ℝ))
    (fun t ht => (hg t ht).const_mul _)
    (by
      intro t ht
      have pos := positiveDen ha hb h (st t ht)
      have q := div_le_div_of_nonneg_left (pow_nonneg ht.1 m)
        (positiveDen ha hb h ht) (monotoneDen ha hb hs.1 hs.2 ht.1)
      rw [sub_zero,abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg (st t ht).1 m)
        pos.le) hs.1), mul_pow]
      calc
        _ = s^(m+1)*(t^m/D a b (s*t)) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left q (pow_nonneg hs.1 _))
    (by simp [hz])
  simpa using res

theorem recurrence (a b H f u v w m : ℝ)
    (h : (m+1)*w = H*f+a*m*v+b*(m-1)*u) :
    (m+1)*w-a*m*v-b*(m-1)*u-H*f = 0 := by linarith

theorem leadingDefect {d x l r : ℝ} (hd : 0 ≤ d)
    (h : |r+(d+1)*x| ≤ l) : |r| ≤ (d+1)*|x|+l := by
  have g := abs_sub_le r (-(d+1)*x) 0
  rw [sub_zero, sub_zero, neg_mul, sub_neg_eq_add, abs_neg, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ d+1)] at g
  linarith

theorem transferGate {y z x r ε : ℝ} (h : |x-z| ≤ r)
    (ht : |y-z|+r ≤ ε) : |x-y| ≤ ε := by
  linarith [abs_sub_le x z y, abs_sub_comm z y]
end Flux
end

-- Source module Forecast
noncomputable section
namespace Forecast
open Set
variable {X J T : Type} {S : Set X} {Y : X → T → ℝ} {U : X → J → ℝ}
  {F : (J → ℝ) → T → ℝ} {n : ℕ} {ε η ρ : ℝ}

def Close {I : Type} (x y : I → ℝ) (r : ℝ) := ∀ i, |x i - y i| ≤ r

def Book {I : Type} (S : Set X) (G : X → I → ℝ) (r : ℝ) (n : ℕ) :=
  ∃ D : Fin n → I → ℝ, ∀ x ∈ S, ∃ i, Close (G x) (D i) r

theorem upper (rem : ∀ x ∈ S, Close (Y x) (F (U x)) η)
    (approx : ∀ u v, Close u v ρ → Close (F u) (F v) (ε-η))
    (h : Book S U ρ n) : Book S Y ε n := by
  obtain ⟨D,H⟩ := h
  refine ⟨fun i => F (D i), fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := H x hx
  refine ⟨i,fun t => ?_⟩
  exact (abs_sub_le _ (F (U x) t) _).trans ((add_le_add (rem x hx t) (approx _ _ hi t)).trans (by linarith))

theorem lower (rem : ∀ x ∈ S, Close (Y x) (F (U x)) η)
    (inv : ∀ u v, Close (F u) (F v) (2*(ε+η)) → Close u v ρ)
    (h : Book S Y ε n) : Book S U ρ n := by
  classical
  obtain ⟨D,H⟩ := h
  let hit := fun i x => x ∈ S ∧ Close (Y x) (D i) ε
  let C := fun i => if e : ∃ x, hit i x then U e.choose else 0
  refine ⟨C,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := H x hx
  have e : ∃ y, hit i y := ⟨x,hx,hi⟩
  have hy := e.choose_spec
  refine ⟨i,?_⟩
  unfold C
  rw [dite_eq_left e]
  apply inv
  intro t
  have a := abs_le.mp (rem x hx t)
  have b := abs_le.mp (rem e.choose hy.1 t)
  have c := abs_le.mp (hi t)
  have d := abs_le.mp (hy.2 t)
  apply abs_le.mpr
  constructor <;> linarith

theorem packing {k : ℕ} (p : Fin k → X) (mem : ∀ i, p i ∈ S)
    (sep : ∀ i j, i ≠ j → ∃ t, 2*ε < |Y (p i) t - Y (p j) t|)
    (h : Book S Y ε n) : k ≤ n := by
  obtain ⟨D,H⟩ := h
  choose f hf using fun i => H _ (mem i)
  have inj : Function.Injective f := by
    intro i j e
    by_contra hne
    obtain ⟨t,ht⟩ := sep i j hne
    have a := hf i t
    rw [e] at a
    have b := hf j t
    rw [abs_sub_comm] at b
    exact ht.not_ge ((abs_sub_le _ (D (f j) t) _).trans (by linarith))
  simpa using Fintype.card_le_of_injective f inj

/-- Two sampled times recover both coefficients even for a scalar forecast. -/
theorem twoTimes {a b c d r : ℝ} (h1 : |(a+b)-(c+d)| ≤ r)
    (h2 : |(2*a+4*b)-(2*c+4*d)| ≤ r) : |a-c| ≤ 5*r/2 ∧ |b-d| ≤ 3*r/2 := by
  have := abs_le.mp h1
  have := abs_le.mp h2
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem gramArea (a b c d : ℝ) :
    (1+a^2+c^2)*(1+b^2+d^2)-(a*b+c*d)^2 =
    1+(a^2+b^2+c^2+d^2)+(a*d-b*c)^2 := by ring

/-- Universal upper bound for approximating a family of filters. -/
theorem routed {A : Type} (choose : X → A) (predict : A → X → T → ℝ)
    (risk : A → X → ℝ) (margin : ℝ)
    (valid : ∀ x ∈ S, ∀ a, Close (Y x) (predict a x) (risk a x + margin))
    (accept : ∀ x ∈ S, risk (choose x) x ≤ ε-margin) :
    ∀ x ∈ S, Close (Y x) (predict (choose x) x) ε := by
  intro x hx t
  exact (valid x hx _ t).trans (by linarith [accept x hx])


/-- A dataset-independent ambiguity bound even when the observation is noisy. -/
theorem obstruction (x y : X) (hx : x ∈ S) (hy : y ∈ S) (t : T)
    (h : 2*ε < |Y x t - Y y t|) : ¬ Book S Y ε 1 := by
  rintro ⟨D,H⟩
  obtain ⟨i,hi⟩ := H x hx
  obtain ⟨j,hj⟩ := H y hy
  have a := hi t
  rw [Subsingleton.elim i j] at a
  have b := hj t
  rw [abs_sub_comm] at b
  exact h.not_ge ((abs_sub_le _ (D j t) _).trans (by linarith))

variable {w : ℝ} {a : T → ℝ}
def ray (a : T → ℝ) (x : ℝ) (t : T) := x*a t

theorem rayUpper (_hw : 0 ≤ w) (he : 0 < ε) (ha : ∀ t, |a t| ≤ 1) :
    Book (Icc 0 w) (ray a) ε (⌊w/ε⌋₊+1) := by
  refine ⟨fun i => ray a (i.val*ε), fun x hx => ?_⟩
  let k := ⌊x/ε⌋₊
  have hk : k ≤ ⌊w/ε⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 he.le)
  refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,fun t => ?_⟩
  have h0 : (k : ℝ)*ε ≤ x := (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg hx.1 he.le))
  have h1 : x < ((k : ℝ)+1)*ε := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one (x/ε))
  change |x*a t - (k:ℝ)*ε*a t| ≤ ε
  rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h0)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr h0) (ha t)).trans (by linarith)

theorem rayLower (hw : 0 ≤ w) (he : 0 < ε) (ha : ∃ t, a t = 1)
    (H : Book (Icc 0 w) (ray a) ε n) : ⌊w/(3*ε)⌋₊+1 ≤ n := by
  let k := ⌊w/(3*ε)⌋₊
  let p : Fin (k+1) → ℝ := fun i => i.val*(3*ε)
  obtain ⟨t,ht⟩ := ha
  have hp : 0 < 3*ε := by positivity
  have gap (i j : Fin (k+1)) (h : i < j) : 2*ε < p j-p i := by
    have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold p
    nlinarith [mul_le_mul_of_nonneg_right l hp.le]
  refine packing p ?_ ?_ H
  · intro i
    have hl : (i.val:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact ⟨by unfold p; positivity,(le_div_iff₀ hp).mp
      (hl.trans (Nat.floor_le (div_nonneg hw hp.le)))⟩
  · intro i j h
    refine ⟨t,?_⟩
    simp only [ray,ht,mul_one]
    rcases lt_or_gt_of_ne h with h|h
    · rw [abs_sub_comm];exact (gap i j h).trans_le (le_abs_self _)
    · exact (gap j i h).trans_le (le_abs_self _)

theorem powerCosts (δ h : ℝ) (p q : ℕ) (hd : 0 < δ) (hh : 0 < h) (he : 0 < ε)
    (ha : ∀ t, |a t| ≤ 1) (peak : ∃ t, a t = 1) :
    let w := δ^p*h^q
    (Book (Icc 0 w) (ray a) ε (⌊w/ε⌋₊+1)) ∧
    ∀ n, Book (Icc 0 w) (ray a) ε n → ⌊w/(3*ε)⌋₊+1 ≤ n := by
  intro w
  have hw : 0 ≤ w := by unfold w; positivity
  exact ⟨rayUpper hw he ha,fun _ => rayLower hw he peak⟩


/-- Exact differential inclusion for a scalar integrator with arbitrary hidden power. -/
theorem hiddenODE (x : ℝ) (p : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s * x^p) (x^p) t := by
  simpa using (hasDerivAt_id' t).mul_const (x^p)

/-- Equivalent budgets from the largest singular widths and the determinant in two dimensions. -/
theorem twoWidths (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1+u^2)*(1+v^2) ≤ ((1+u)*(1+v))^2 ∧
    ((1+u)*(1+v))^2 ≤ 4*((1+u^2)*(1+v^2)) := by
  rw [mul_pow]
  constructor
  · exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  · rw [show 4*((1+u^2)*(1+v^2))=2*(1+u^2)*(2*(1+v^2)) by ring]
    exact mul_le_mul (by nlinarith [sq_nonneg (u-1)]) (by nlinarith [sq_nonneg (v-1)])
      (by positivity) (by positivity)

/-- If two coordinates can move only together, counting them separately overestimates cost. -/
theorem duplicate (g : X → ℝ) (S : Set X) (ε : ℝ) (n : ℕ) :
    Book S (fun x (_ : Bool) => g x) ε n ↔ Book S (fun x (_ : Unit) => g x) ε n := by
  constructor
  · rintro ⟨D,H⟩
    refine ⟨fun i _ => D i true,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := H x hx
    exact ⟨i,fun _ => hi true⟩
  · rintro ⟨D,H⟩
    refine ⟨fun i _ => D i (),fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := H x hx
    exact ⟨i,fun _ => hi ()⟩

theorem breakEven (base fast check extra fraction : ℝ) (he : 0 < extra) :
    fast + check + fraction*extra < base ↔ fraction < (base-fast-check)/extra := by
  rw [lt_div_iff₀ he]; constructor <;> intro <;> linarith

theorem geometricTail (a e q : ℝ) (h : e ≤ a+q*e) (hq : q < 1) :
    e ≤ a/(1-q) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
  linarith
end Forecast
end

-- Source module Lattice
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

structure Active (p q r : Wave) : Prop where
  closed : p+q+r=0
  nz : det p q ≠ 0
  ab : energy p ≠ energy q
  bc : energy q ≠ energy r
  ac : energy p ≠ energy r
def Off (p q r : Wave) := ∀ a ∈ ({p,q,r,-p,-q,-r} : Finset Wave), a ≠ force 4
def six (p q r : Wave) : Finset Wave := {p,q,r,-p,-q,-r}
def orbit (p q r : Wave) : Finset (Wave × Wave) :=
  {(p,q),(p,r),(q,p),(q,r),(r,p),(r,q),(-p,-q),(-p,-r),(-q,-p),(-q,-r),(-r,-p),(-r,-q)}
def cr (a b : Wave) : ℤ := a.2*b.1-a.1*b.2
def tag (p q k : Wave) := cr k q + 3*cr p k
variable {p q r : Wave}
theorem Active.tags (g : Active p q r) :
    cr p q ≠ 0 ∧ tag p q (p) = (1)*cr p q ∧
    tag p q (q) = (3)*cr p q ∧
    tag p q (r) = (-4)*cr p q ∧
    tag p q (-p) = (-1)*cr p q ∧
    tag p q (-q) = (-3)*cr p q ∧
    tag p q (-r) = (4)*cr p q := by
  have hr : r = -(p+q) := by exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact g.closed)
  have H := g.nz
  unfold det at H
  refine ⟨?_,?_⟩
  · unfold cr; exact_mod_cast H
  · rw [hr];simp only [tag,cr,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem tagNeg (p q a : Wave) : tag p q (-a) = -tag p q a := by
  simp [tag,cr];ring

theorem Active.distinct (g : Active p q r) :
    p ≠ q ∧ p ≠ r ∧ p ≠ -p ∧ p ≠ -q ∧ p ≠ -r ∧ p ≠ 0 ∧ q ≠ r ∧ q ≠ -p ∧ q ≠ -q ∧ q ≠ -r ∧ q ≠ 0 ∧ r ≠ -p ∧ r ≠ -q ∧ r ≠ -r ∧ r ≠ 0 ∧ -p ≠ -q ∧ -p ≠ -r ∧ -p ≠ 0 ∧ -q ≠ -r ∧ -q ≠ 0 ∧ -r ≠ 0 := by
  obtain ⟨h,a,b,c,d,e,f⟩ := g.tags
  have z : tag p q 0 = 0 := by simp [tag,cr]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (?_ ))))))))))))))))))))
  all_goals intro he;have := congrArg (tag p q) he; omega

theorem Active.only (g : Active p q r) {x y : Wave} (hx : x ∈ six p q r)
    (hy : y ∈ six p q r) (hz : -(x+y) ∈ six p q r) : (x,y) ∈ orbit p q r := by
  obtain ⟨h,a,b,c,d,e,f⟩ := g.tags
  have l : tag p q (-(x+y)) = -(tag p q x + tag p q y) := by simp [tag,cr];ring
  have Z : tag p q (-(x+y)) = (1)*cr p q ∨ tag p q (-(x+y)) = (3)*cr p q ∨ tag p q (-(x+y)) = (-4)*cr p q ∨ tag p q (-(x+y)) = (-1)*cr p q ∨ tag p q (-(x+y)) = (-3)*cr p q ∨ tag p q (-(x+y)) = (4)*cr p q := by
    simp only [six, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hh|hh|hh|hh|hh|hh <;> rw [hh] <;> tauto
  simp only [six, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | omega | simp [orbit]
end XL.Link
end

-- Source module Transfer
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {p q r : Wave}
def prod (w : Field) (a : Wave × Wave) : ℝ :=
  (w a.1*w a.2*w (-(a.1+a.2))).re
def coeff (a : Wave × Wave) := energy (-(a.1+a.2))*kernel a.1 a.2
def massT (p q r : Wave) := ∑ a ∈ orbit p q r, coeff a

theorem Active.sums (g : Active p q r) :
    -(p+q) = r ∧
    -(p+r) = q ∧
    -(q+p) = r ∧
    -(q+r) = p ∧
    -(r+p) = q ∧
    -(r+q) = p ∧
    -(-p+-q) = -r ∧
    -(-p+-r) = -q ∧
    -(-q+-p) = -r ∧
    -(-q+-r) = -p ∧
    -(-r+-p) = -q ∧
    -(-r+-q) = -p := by
  have hr : r = -(p+q) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact g.closed)
  rw [hr]
  repeat' constructor
  all_goals abel

theorem Active.same (g : Active p q r) {w : Field} (hw : RealField w)
    {a : Wave × Wave} (ha : a ∈ orbit p q r) : prod w a = (w p*w q*w r).re := by
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11⟩ := g.sums
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at ha
  have eq (a b c : ℂ) : (conj a*conj b*conj c).re=(a*b*c).re := by
    rw [← map_mul,← map_mul,Complex.conj_re]
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [prod,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,hw p,hw q,hw r,eq]
  all_goals congr 1; ring

theorem Active.vanish (g : Active p q r) {w : Field} (hs : Supported (↑(six p q r)) w)
    {a : Wave × Wave} (ha : a ∉ orbit p q r) : prod w a = 0 := by
  by_cases x : a.1 ∈ six p q r
  · by_cases y : a.2 ∈ six p q r
    · have h : -(a.1+a.2) ∉ six p q r := fun hz => ha (g.only x y hz)
      unfold prod; rw [hs _ h,mul_zero,Complex.zero_re]
    · simp [prod, hs _ y]
  · simp [prod, hs _ x]

theorem Active.contraction (g : Active p q r) {w : Field} (hw : RealField w)
    (hs : Supported (↑(six p q r)) w) : rawT w = massT p q r * (w p*w q*w r).re := by
  change (∑' a, coeff a * prod w a) = _
  rw [tsum_eq_sum (s:=orbit p q r) (fun a ha => by rw [g.vanish hs ha,mul_zero]),massT,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => by rw [g.same hw ha]

theorem Active.sumOrbit (g : Active p q r) (F : Wave × Wave → ℝ) :
    (∑ a ∈ orbit p q r, F a) = F (p,q)+F (p,r)+F (q,p)+F (q,r)+F (r,p)+F (r,q)+F (-p,-q)+F (-p,-r)+F (-q,-p)+F (-q,-r)+F (-r,-p)+F (-r,-q) := by
  obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩ := g.distinct
  simp [orbit,Finset.sum_insert,d0,d1,d2,d3,d4,d6,d7,d8,d9,d11,d12,d13,d15,d16,d18,add_assoc]

theorem Active.nonzero (g : Active p q r) : massT p q r ≠ 0 := by
  obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩ := g.distinct
  have a : energy p ≠ 0 := by linarith [energyOne d5]
  have b : energy q ≠ 0 := by linarith [energyOne d10]
  have c : energy r ≠ 0 := by linarith [energyOne d14]
  have hr : r = -(p+q) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact g.closed)
  have dn (x y : Wave) : det (-x) (-y) = det x y := by simp [det]
  have da (x y : Wave) : det x y = -det y x := by simp [det];ring
  have dp : det q r = det p q := by rw [hr];simp [det];ring
  have dr : det r p = det p q := by rw [hr];simp [det];ring
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11⟩ := g.sums
  have z : massT p q r =
      -2 * det p q * (Flux.numerator (energy p) (energy q) (energy r)/(energy p*energy q*energy r)) := by
    rw [massT,g.sumOrbit,← Flux.contraction _ _ _ a b c]
    simp only [coeff,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,kernel,dn,eneg,da p r,da q p,da r q,dp,dr]
    ring
  rw [z,Flux.alternating]
  exact mul_ne_zero (mul_ne_zero (by norm_num) g.nz)
    (div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr g.ab) (sub_ne_zero.mpr g.bc))
      (sub_ne_zero.mpr g.ac)) (mul_ne_zero (mul_ne_zero a b) c))
end XL.Link
end

-- Source module Fields
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

abbrev X := {z : ℂ × ℂ × ℂ // ‖z.1‖ = 1 ∧ ‖z.2.1‖ = 1 ∧ ‖z.2.2‖ = 1}
def wave (p q r : Wave) (z : X) (x : Wave) : ℂ :=
  if x = p then z.val.1 else
  if x = q then z.val.2.1 else
  if x = r then z.val.2.2 else
  if x = -p then conj z.val.1 else
  if x = -q then conj z.val.2.1 else
  if x = -r then conj z.val.2.2 else 0
def diag (u : ℂ) (h : ‖u‖=1) : X := ⟨(u,u,u),h,h,h⟩
def mark (z : X) := (z.val.1*z.val.2.1*z.val.2.2).re
variable {p q r : Wave}
theorem Active.atSix (g : Active p q r) (z : X) :
    wave p q r z (p) = z.val.1 ∧
    wave p q r z (q) = z.val.2.1 ∧
    wave p q r z (r) = z.val.2.2 ∧
    wave p q r z (-p) = conj z.val.1 ∧
    wave p q r z (-q) = conj z.val.2.1 ∧
    wave p q r z (-r) = conj z.val.2.2 := by
  obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩ := g.distinct
  simp only [wave,ite_true,ite_eq_right d0.symm,ite_eq_right d1.symm,ite_eq_right d6.symm,
    ite_eq_right d2.symm,ite_eq_right d7.symm,ite_eq_right d11.symm,ite_eq_right d3.symm,ite_eq_right d8.symm,ite_eq_right d12.symm,
    ite_eq_right d15.symm,ite_eq_right d4.symm,ite_eq_right d9.symm,ite_eq_right d13.symm,ite_eq_right d16.symm,ite_eq_right d18.symm,
    and_self]
theorem outside (p q r : Wave) (z : X) : Supported (↑(six p q r)) (wave p q r z) := by
  intro k hk
  simp only [Finset.mem_coe,six,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  simp [wave,hk]
theorem Active.reality (g : Active p q r) (z : X) : RealField (wave p q r z) := by
  intro k
  obtain ⟨a,b,c,d,e,f⟩ := g.atSix z
  by_cases hk : k ∈ six p q r
  · simp only [six,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [neg_neg,a,b,c,d,e,f,starRingEnd_self_apply]
  · have h : -k ∉ six p q r := by
      simp only [six,Finset.mem_insert,Finset.mem_singleton,neg_eq_iff_eq_neg,neg_neg] at hk ⊢
      tauto
    rw [outside p q r z _ h,outside p q r z _ hk,map_zero]

theorem Active.power (g : Active p q r) (z : X) (k : Wave) :
    ‖wave p q r z k‖ = if k ∈ six p q r then 1 else 0 := by
  split_ifs with hk
  · obtain ⟨a,b,c,d,e,f⟩ := g.atSix z
    simp only [six,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [a,b,c,d,e,f,Complex.norm_conj,z.property.1,z.property.2.1,z.property.2.2]
  · rw [outside p q r z _ hk,norm_zero]

theorem Active.full (g : Active p q r) {w : NS.Field} (hw : RealField w)
    (hp : ∀ k, ‖w k‖ = if k ∈ six p q r then 1 else 0) :
    ∃ z : X, wave p q r z = w := by
  let z : X := ⟨(w p,w q,w r),by simp [hp,six]⟩
  refine ⟨z,?_⟩
  funext k
  obtain ⟨a,b,c,d,e,f⟩ := g.atSix z
  by_cases hk : k ∈ six p q r
  · simp only [six,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with u|u|u|u|u|u <;> rw [u] <;> simp only [a,b,c,d,e,f,hw p,hw q,hw r,z]
  · rw [outside p q r z _ hk]
    exact (norm_eq_zero.mp (by rw [hp k,ite_eq_right hk])).symm

theorem Active.data (g : Active p q r) (m : ℕ) :
    ∃ a : ℝ, Data m a (wave p q r) := by
  let s := six p q r
  let b := ∑ k ∈ s, (W m k)^2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨√b,Real.sqrt_nonneg _,g.reality,?_,?_,?_⟩
  · intro z
    obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩ := g.distinct
    exact outside p q r z _ (by
      simp only [Finset.mem_coe,six,Finset.mem_insert,Finset.mem_singleton]
      exact fun h => by rcases h with e|e|e|e|e|e <;> first | exact d5 e.symm | exact d10 e.symm | exact d14 e.symm | exact d17 e.symm | exact d19 e.symm | exact d20 e.symm)
  · intro k
    unfold wave
    split_ifs <;> fun_prop
  · intro z
    refine ⟨Real.sqrt_nonneg _,fun k => mul_nonneg (norm_nonneg _) (wp m k).le,?_⟩
    intro u
    rw [Real.sq_sqrt hb]
    have eq : ∑ k ∈ u, (‖wave p q r z k‖ * W m k)^2 = ∑ k ∈ u.filter (· ∈ s), W m k ^2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rw [g.power]
      unfold s; split <;> simp
    rw [eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => sq_nonneg _)
end XL.Link
end

-- Source module Report
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {p q r : Wave}
def Match (J : Set (Wave × Wave)) (u v : NS.Field) :=
  (∀ k, ‖u k‖ = ‖v k‖) ∧ (u (force 4)).re = (v (force 4)).re ∧
  (adv u (force 4)).re = (adv v (force 4)).re ∧ ∀ a ∈ J, prod u a = prod v a
def Omit (p q r : Wave) (J : Set (Wave × Wave)) := ∀ a ∈ J, a ∉ orbit p q r
theorem reflMatch (J) (w : NS.Field) : Match J w w := ⟨fun _ => rfl,rfl,rfl,fun _ _ => rfl⟩
theorem forceZero (h : Off p q r) (z : X) : wave p q r z (force 4) = 0 :=
  outside _ _ _ z _ (fun hf => h _ hf rfl)

theorem Active.diagonal (g : Active p q r) (h : Off p q r) {J : Set (Wave × Wave)}
    (miss : Omit p q r J) {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    Match J (wave p q r (diag u hu)) (wave p q r (diag v hv)) := by
  refine ⟨fun k => by rw [g.power,g.power],by rw [forceZero h,forceZero h],?_,
    fun _ hj => by rw [g.vanish (outside p q r _) (miss _ hj),g.vanish (outside p q r _) (miss _ hj)]⟩
  have unit (z : ℂ) (hz : ‖z‖=1) : z*conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];norm_num
  have aux (x y : Wave) (he : x+y=force 4) :
      (kernel x y : ℂ)*(wave p q r (diag u hu) x * wave p q r (diag u hu) y) =
      (kernel x y : ℂ)*(wave p q r (diag v hv) x * wave p q r (diag v hv) y) := by
    by_cases hx : x ∈ six p q r
    · by_cases hy : y ∈ six p q r
      · obtain ⟨a,b,c,d,e,f⟩ := g.atSix (diag u hu)
        obtain ⟨a',b',c',d',e',f'⟩ := g.atSix (diag v hv)
        obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11⟩ := g.sums
        have diag0 (x : Wave) : kernel x x = 0 := by simp [kernel,det,mul_comm]
        have bad : -(x+y) ∉ six p q r := by
          rw [he]
          intro hf
          apply h (force 4) _ rfl
          simp only [six,Finset.mem_insert,Finset.mem_singleton,neg_eq_iff_eq_neg,neg_neg] at hf
          simp only [Finset.mem_insert,Finset.mem_singleton]
          tauto
        simp only [six,Finset.mem_insert,Finset.mem_singleton] at hx hy bad
        rcases hx with x0|x0|x0|x0|x0|x0 <;> rcases hy with y0|y0|y0|y0|y0|y0 <;> subst x <;> subst y
        all_goals first
          | solve | simp only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,not_true_eq_false,or_true,true_or] at bad
          | solve | simp only [diag0,Complex.ofReal_zero,zero_mul]
          | solve | simp only [a,b,c,d,e,f,a',b',c',d',e',f']; simp only [diag,mul_comm (conj u) u,mul_comm (conj v) v,unit u hu,unit v hv]
      · simp only [outside p q r _ y hy,mul_zero]
    · simp only [outside p q r _ x hx,zero_mul]
  congr 1
  apply tsum_congr
  intro x
  exact aux x (force 4-x) (by abel)

theorem sameMom {u v : NS.Field} (h : ∀ k, ‖u k‖ = ‖v k‖) (t : Test) :
    moment t u = moment t v := by
  unfold moment pairing
  simp only [dotSq,h]
theorem sameI {u v : NS.Field} {J} (h : Match J u v) (ν : ℝ) :
    inject 4 (rhs univ 4 ν u) = inject 4 (rhs univ 4 ν v) := by
  simp only [inject,rhs,project,mem_univ,ite_true,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,zero_mul,h.2.1,h.2.2.1]
end XL.Link
end

-- Source module Phases
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

def reg := diag Complex.I Complex.norm_I
def crit := diag 1 norm_one
def triple (z : X) := z.val.1*z.val.2.1*z.val.2.2
theorem phaseLip {z x : X} {d : ℝ} (h : dist z x ≤ d) :
    ‖triple z-triple x‖ ≤ 3*d := by
  change dist z.val x.val ≤ d at h
  simp only [Prod.dist_eq,max_le_iff] at h
  simp only [dist_eq_norm] at h
  have E : triple z-triple x =
    (z.val.1-x.val.1)*z.val.2.1*z.val.2.2+
    x.val.1*(z.val.2.1-x.val.2.1)*z.val.2.2+
    x.val.1*x.val.2.1*(z.val.2.2-x.val.2.2) := by unfold triple;ring
  rw [E]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul,z.property.2.1,z.property.2.2,x.property.1,x.property.2.1,mul_one,one_mul]
  linarith [h.1,h.2.1,h.2.2]
theorem regUpper {z : X} {d : ℝ} (hd : 0 < d) (h : dist z reg ≤ d) :
    |mark z-mark reg| ≤ 5*d^1 := by
  have h1 := (Complex.abs_re_le_norm _).trans (phaseLip h)
  rw [Complex.sub_re] at h1
  unfold mark
  exact h1.trans (by linarith)
theorem criticalUpper {z : X} {d : ℝ} (_hd : 0 < d) (h : dist z crit ≤ d) :
    |mark z-mark crit| ≤ 5*d^2 := by
  have h1 := phaseLip h
  have z1 : ‖triple z‖ = 1 := by simp [triple,z.property]
  have c1 : triple crit = 1 := by simp [triple,crit,diag]
  rw [c1] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have eq : ‖triple z-1‖^2 = 2-2*(triple z).re := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,z1]
    simp;ring
  change |(triple z).re - (triple crit).re| ≤ _
  rw [c1,Complex.one_re]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith [sq_nonneg ‖triple z-1‖]⟩
def root (t : ℝ) := √(1-t^2)
def R (t : ℝ) : ℂ := ⟨t,root t⟩
def C (t : ℝ) : ℂ := ⟨root t,t⟩
theorem arc {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ‖R t‖=1 ∧ ‖C t‖=1 ∧ ‖R t-Complex.I‖ ≤ 2*t ∧ ‖C t-1‖ ≤ 2*t ∧
    t ≤ -((R t)*(R t)*(R t)).re ∧ t^2/2 ≤ 1-((C t)*(C t)*(C t)).re := by
  have hs : root t ^ 2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
  have hn : 0 ≤ root t := Real.sqrt_nonneg _
  have hu : root t ≤ 1 := by nlinarith
  have hh : (1-root t)^2 ≤ t^2 := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]
  have l (z : ℂ) (e : ‖z‖^2 = 1) : ‖z‖=1 := by nlinarith [norm_nonneg z]
  have b (z : ℂ) (e : ‖z‖^2 ≤ (2*t)^2) : ‖z‖ ≤ 2*t := by nlinarith [norm_nonneg z]
  refine ⟨l _ ?_,l _ ?_,b _ ?_,b _ ?_,?_,?_⟩
  · rw [Complex.sq_norm,Complex.normSq_apply];simp only [R];nlinarith
  · rw [Complex.sq_norm,Complex.normSq_apply];simp only [C];nlinarith
  · rw [Complex.sq_norm,Complex.normSq_apply];simp [R];nlinarith
  · rw [Complex.sq_norm,Complex.normSq_apply];simp [C];nlinarith
  · simp only [R,Complex.mul_re,Complex.mul_im]
    nlinarith [congrArg (fun x : ℝ => x*t) hs, mul_le_mul_of_nonneg_right
      (show t^2 ≤ 1/4 by nlinarith) ht]
  · simp only [C,Complex.mul_re,Complex.mul_im]
    nlinarith [congrArg (fun x : ℝ => x*root t) hs,mul_nonneg hn (sq_nonneg t),
      sq_nonneg (1-root t)]
def Wide (x : X) (j : ℕ) :=
  ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ u ∈ Icc 0 (d^j/8),
    ∃ (a : ℂ) (ha : ‖a‖=1), dist (diag a ha) x ≤ d ∧ mark x - mark (diag a ha) = u
theorem regWide : Wide reg 1 := by
  intro d hd hd' u hu
  let f := fun t => -((R t)*(R t)*(R t)).re
  have cont : Continuous f := by
    simp only [f,R,Complex.mul_re,Complex.mul_im]
    unfold root;fun_prop
  have he : f 0 = 0 := by simp [f,R]
  have H := arc (t:=d/2) (by linarith) (by linarith)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ d/2 by linarith)
    cont.continuousOn (show u ∈ Icc (f 0) (f (d/2)) from
    ⟨he.le.trans hu.1, le_trans (by linarith [hu.2] : u ≤ d/2) H.2.2.2.2.1⟩)
  have A := arc ht.1 (by linarith [ht.2])
  refine ⟨R t,A.1,?_,?_⟩
  · change dist (R t,R t,R t) (Complex.I,Complex.I,Complex.I) ≤ d
    simp only [Prod.dist_eq,max_self]; rw [dist_eq_norm]
    linarith [ht.2,A.2.2.1]
  · rw [show mark reg = 0 by simp [mark,reg,diag],zero_sub]
    exact eq
theorem critWide : Wide crit 2 := by
  intro d hd hd' u hu
  let f := fun t => 1-((C t)*(C t)*(C t)).re
  have cont : Continuous f := by
    simp only [f,C,Complex.mul_re,Complex.mul_im]
    unfold root;fun_prop
  have he : f 0 = 0 := by simp [f,C,root]
  have H := arc (t:=d/2) (by linarith) (by linarith)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ d/2 by linarith)
    cont.continuousOn (show u ∈ Icc (f 0) (f (d/2)) from
    ⟨he.le.trans hu.1,le_trans (by linarith [hu.2] : u ≤ (d/2)^2/2) H.2.2.2.2.2⟩)
  have A := arc ht.1 (by linarith [ht.2])
  refine ⟨C t,A.2.1,?_,?_⟩
  · change dist (C t,C t,C t) ((1:ℂ),1,1) ≤ d
    simp only [Prod.dist_eq,max_self]; rw [dist_eq_norm]
    linarith [ht.2,A.2.2.2.1]
  · rw [show mark crit = 1 by simp [mark,crit,diag]]
    exact eq
end XL.Link
end

-- Source module Coding
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 300000
set_option maxRecDepth 3000

variable {B : Type} {S : Set B} {U : B → Pair} {Y : B → Code.Path} {b : Code.Path}
  {a v h w c : ℝ} {x : B}
def allows (S : Set B) (Y : B → Code.Path) (h : ℝ) (k : ℕ) :=
  ∃ D : Fin k → Code.Path, Reliable S Y h D
def Least (S : Set B) (Y : B → Code.Path) (h : ℝ) (k : ℕ) :=
  IsLeast {i | allows S Y h i} k
theorem one (hh : 0 < h) (ex : Expansion S Y U a v h b) (hx : x ∈ S)
    (fixed : ∀ y ∈ S, U y = U x) : Least S Y h 1 := by
  refine ⟨⟨fun _ => path b a v (U x), fun y hy => ⟨0,fun t ht => ?_⟩⟩,?_⟩
  · have H := ex y hy t ht
    rw [fixed y hy] at H
    exact ⟨H.1.trans (by linarith [pow_pos hh 3]),H.2.trans (by linarith [pow_pos hh 3])⟩
  · rintro k ⟨D,H⟩
    obtain ⟨i,_⟩ := H x hx
    exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)

theorem oneUp (hh : 0 < h) (hw : 0 < w) (hc : 0 < c)
    (ex : Expansion S Y U a v h b)
    (H : ∀ y ∈ S, (U y).1 = (U x).1 ∧ |(U y).2-(U x).2| ≤ c*w) :
    ∃ k : ℕ, (k:ℝ) ≤ Three.overhead c a v * (1+w/h) ∧ allows S Y h k := by
  have he : 0 < step a v h := by unfold step;positivity
  refine ⟨_,Three.count hh hc hw a v,
    fun i => path b a v ((U x).1,approx (U x).2 (c*w) (step a v h) i),fun y hy => ?_⟩
  obtain ⟨i,hi⟩ := mesh he (H y hy).2
  refine ⟨i,fun t ht => ?_⟩
  have l : |(U y).1-(U x).1| ≤ step a v h := by rw [(H y hy).1,sub_self,abs_zero];exact he.le
  have G := pathError (b:=b) (w:=((U x).1,approx (U x).2 (c*w) (step a v h) i))
    (u:=U y) hh ht l hi
  have F := ex y hy t ht
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add F.1 G.1).trans (by linarith)),
    (abs_sub_le _ _ _).trans ((add_le_add F.2 G.2).trans (by linarith))⟩

def toll (a v c : ℝ) := 1+24*(gain a v/|c|)
theorem oneDown (hv : 0 < v) (hh : 0 < h) (hw : 0 < w) (hc : c ≠ 0)
    (ex : Expansion S Y U a v h b)
    (span : ∀ t ∈ Icc 0 (w/8), ∃ y ∈ S, (U x).2-(U y).2=c*t)
    {k : ℕ} (H : allows S Y h k) : 1+w/h ≤ toll a v c * k := by
  obtain ⟨D,G⟩ := H
  let e := gain a v*h/|c|
  have he : 0 < e := by unfold e gain; positivity
  have bk : Forecast.Book (Icc 0 (w/8)) (Forecast.ray (fun _ : Unit => (1:ℝ))) e k := by
    refine ⟨fun i _ => ((U x).2-(readout b a v h (D i h)).2)/c, fun t ht => ?_⟩
    obtain ⟨y,hy,eq⟩ := span t ht
    obtain ⟨i,hi⟩ := G y hy
    refine ⟨i,fun _ => ?_⟩
    have Hh : h ∈ Icc h (2*h) := ⟨le_rfl,by linarith⟩
    obtain ⟨l,r⟩ := (decode hv hh (ex y hy h Hh) (hi h Hh)).2
    change |t*1 - ((U x).2-(readout b a v h (D i h)).2)/c| ≤ _
    rw [mul_one,show t - ((U x).2-(readout b a v h (D i h)).2)/c =
      ((readout b a v h (D i h)).2-(U y).2)/c by field_simp;linarith,abs_div]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
  have f := Forecast.rayLower (by positivity) he ⟨(),rfl⟩ bk
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kt : (w/8)/(3*e) ≤ (k:ℝ) := by
    refine (Nat.lt_floor_add_one _).le.trans ?_
    exact_mod_cast f
  have eq := (div_le_iff₀ (by positivity : 0 < 3*e)).mp kt
  have le : w/h ≤ 24*(gain a v/|c|)*k := by
    rw [div_le_iff₀ hh]
    unfold e at eq
    rw [show 24*(gain a v/|c|)*k*h = 8*(k*(3*(gain a v*h/|c|))) by ring]
    linarith
  unfold toll;linarith
end XL.Link
end

-- Source module Evolution
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {p q r : Wave} {ν : ℝ} {m : ℕ}
def admissible (p q r : Wave) (J : Set (Wave × Wave)) (x : X) (d : ℝ) :=
  {z : X | Match J (wave p q r z) (wave p q r x) ∧ dist z x ≤ d}
def Jet2 (ν : ℝ) (w : NS.Field) : Code.Pair :=
  (inject 4 (rhs univ 4 ν w),pairing energy w (rhs univ 4 ν w))
def Physical (p q r : Wave) (m : ℕ) (ν T : ℝ) (w : Curve X) :=
  0 < T ∧ (∀ z, w z 0 = wave p q r z ∧ Strong m (w z)) ∧
  ∀ x : X, Flow w univ 4 ν T 1 x ∧ HBound m x 1 T w
theorem Active.evolve (g : Active p q r) (hv : 0 < ν) (hm : 12 ≤ m) :
    ∃ T w, Physical p q r m ν T w := by
  obtain ⟨a,h⟩ := g.data m
  obtain ⟨T,w,ht,c,b,rr,_,z,i,e⟩ := solve (n:=4) (by decide) hv hm h
  refine ⟨T,w,ht,fun y => ⟨i y,strong b c y⟩,fun x =>
    ⟨⟨ht,one_pos,fun k => (c k).continuousOn,fun y _ t _ => rr y t,fun y _ t _ => z y t,
    fun _ _ _ _ _ hp => False.elim (hp (mem_univ _)),fun y _ => e y⟩,
    ⟨_,fun y _ t _ s => b.sob y t s⟩⟩⟩

theorem Active.jet (g : Active p q r) (off : Off p q r) (ν : ℝ) (z : X) :
    (Jet2 ν (wave p q r z)).2 = massT p q r * mark z -
      2*ν*moment squareW (wave p q r z) := by
  obtain ⟨a,h⟩ := g.data 12
  have B : Bound a (wave p q r z) := by
    intro k
    exact (mul_le_mul_of_nonneg_left (wle (m:=12) (j:=3) (by decide) k) (norm_nonneg _)).trans
      ((h.sob z).le k)
  obtain ⟨e,f,l,_⟩ := g.atSix z
  unfold Jet2
  dsimp only
  rw [balP (A:=univ) B (g.reality z) (fun k h => False.elim (h (mem_univ _)))
    (h.mean z) (by decide) ν,g.contraction (g.reality z) (outside _ _ _ z),e,f,l]
  simp [inject,forceZero off,mark]

theorem Active.difference (g : Active p q r) (off : Off p q r) (ν : ℝ)
    {J : Set (Wave × Wave)} {z x : X} (h : Match J (wave p q r z) (wave p q r x)) :
    let U := Jet2 ν ∘ wave p q r
    (U z).1=(U x).1 ∧ (U x).2-(U z).2=massT p q r*(mark x-mark z) := by
  refine ⟨sameI h ν,?_⟩
  simp only [Function.comp_apply,g.jet off,sameMom h.1]
  ring

theorem expand (off : Off p q r) {T : ℝ} {w : Curve X} (phys : Physical p q r m ν T w)
    (hm : 12 ≤ m) (x : X) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2*ρ ≤ T ∧
      ∀ (J : Set (Wave × Wave)) (d h : ℝ), d ≤ ρ → 0 < h → h ≤ ρ →
      ∃ b, Expansion (admissible p q r J x d) (Target w) (Jet2 ν ∘ wave p q r)
        (((4:ℤ):ℝ)^2) (2*ν) h b := by
  obtain ⟨flow,H⟩ := phys.2.2 x
  obtain ⟨M,F⟩ := flow.sobolev hm H
  have init (y : X) (hy : dist y x ≤ 1) :
      hidden 4 (liftFlow univ 4 ν w y) = (Jet2 ν ∘ wave p q r) y := by
    have e := (F.sol y hy).eqn 0 ⟨le_rfl,phys.1.le⟩
    have k : (liftFlow univ 4 ν w y).w 0 = wave p q r y := (phys.2.1 y).1
    simp only [NS.hidden,Modes.obs,e,k,Function.comp_apply,Jet2]
  let r0 := fun y : X => (fun i : Fin 3 => ![moment NS.inv (wave p q r y),
      moment unitW (wave p q r y),moment energy (wave p q r y)] i)
  have fixed (y : X) (_hy : dist y x ≤ 1) (he : r0 y = r0 x) :
      report 4 (liftFlow univ 4 ν w y) = report 4 (liftFlow univ 4 ν w x) := by
    have eq (z : X) : (liftFlow univ 4 ν w z).w 0 = wave p q r z := (phys.2.1 z).1
    have e0 : moment NS.inv (wave p q r y) = moment NS.inv (wave p q r x) := congrFun he 0
    have e1 : moment unitW (wave p q r y) = moment unitW (wave p q r x) := congrFun he 1
    have e2 : moment energy (wave p q r y) = moment energy (wave p q r x) := congrFun he 2
    simp only [report,Modes.obs,eq,e0,e1,e2,inject,forceZero off]
  obtain ⟨ρ,hp,Hr⟩ := expansion F (by decide) init fixed
  let s := min ρ (min 1 (T/2))
  have hs : 0 < s := lt_min hp (lt_min one_pos (half_pos phys.1))
  have sr : s ≤ ρ := min_le_left _ _
  have lt : s ≤ min 1 (T/2) := min_le_right _ _
  refine ⟨s,hs,lt.trans (min_le_left _ _),by linarith [lt.trans (min_le_right _ _)],?_⟩
  intro J d h hd hh hu
  refine ⟨_,fun y hy => Hr d h (hd.trans sr) hh (hu.trans sr) y ⟨?_,hy.2⟩⟩
  funext i
  simp only [r0,sameMom hy.1.1]
end XL.Link
end

-- Source module Tight
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

theorem tight {B : Type} {S : Set B} {U : B → Pair} {Y : B → Code.Path} {b : Code.Path}
    {a v h w c : ℝ} {x : B}
    (hv : 0 < v) (hh : 0 < h) (hw : 0 < w) (hc : c ≠ 0)
    (ex : Expansion S Y U a v h b)
    (hi : ∀ y ∈ S, (U y).1=(U x).1 ∧ |(U y).2-(U x).2| ≤ |c| *5*w)
    (span : ∀ t ∈ Icc 0 (w/8), ∃ y ∈ S, (U x).2-(U y).2=c*t) :
    ∃ k : ℕ, Least S Y h k ∧
      (toll a v c)⁻¹*(1+w/h) ≤ (k:ℝ) ∧ (k:ℝ) ≤ Three.overhead (|c| *5) a v * (1+w/h) := by
  classical
  have hp : 0 < toll a v c := by unfold toll gain; positivity
  obtain ⟨k,ku,ok⟩ := oneUp (x:=x) (c:=|c| *5) hh hw (by positivity) ex hi
  have existsK : ∃ k : ℕ, allows S Y h k := ⟨k,ok⟩
  have minimal : Least S Y h (Nat.find existsK) :=
    ⟨Nat.find_spec existsK,fun _ hz => Nat.find_min' existsK hz⟩
  refine ⟨Nat.find existsK,minimal,?_,(Nat.cast_le.mpr (Nat.find_min' existsK ok)).trans ku⟩
  exact (inv_mul_le_iff₀ hp).mpr (oneDown (x:=x) hv hh hw hc ex span (Nat.find_spec existsK))
end XL.Link
end

-- Source module Connecting
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 250000
set_option maxRecDepth 3000

variable {p q r : Wave} {ν T : ℝ} {m : ℕ} {w : Curve X} {J : Set (Wave × Wave)}
def Price (p q r : Wave) (J : Set (Wave × Wave)) (w : Curve X) (x : X) (j : ℕ) (T : ℝ) :=
  ∃ l L ρ : ℝ, 0 < l ∧ 0 < L ∧ 0 < ρ ∧ 2*ρ ≤ T ∧
    ∀ d h : ℝ, 0 < d → d ≤ ρ → 0 < h → h ≤ ρ →
      ∃ k : ℕ, Least (admissible p q r J x d) (Target w) h k ∧
      l*(1+d^j/h) ≤ k ∧ (k:ℝ) ≤ L*(1+d^j/h)
def ConstantCost (p q r : Wave) (J : Set (Wave × Wave)) (w : Curve X) (x : X) (T : ℝ) :=
  ∃ ρ : ℝ, 0 < ρ ∧ 2*ρ ≤ T ∧ ∀ d h : ℝ, 0 < d → d ≤ ρ → 0 < h → h ≤ ρ →
    Least (admissible p q r J x d) (Target w) h 1
theorem Active.price (g : Active p q r) (off : Off p q r) (hv : 0 < ν) (hm : 12 ≤ m)
    (phys : Physical p q r m ν T w) (miss : Omit p q r J)
    {a : ℂ} (ha : ‖a‖=1) (j : ℕ) (wide : Wide (diag a ha) j)
    (thin : ∀ {z : X} {d : ℝ}, 0 < d → dist z (diag a ha) ≤ d →
      |mark z-mark (diag a ha)| ≤ 5*d^j) :
    Price p q r J w (diag a ha) j T := by
  classical
  let x := diag a ha
  obtain ⟨M,eqM⟩ : ∃ t : ℝ, massT p q r = t := ⟨_,rfl⟩
  let A : ℝ := ((4:ℤ):ℝ)^2
  have ne : M ≠ 0 := eqM ▸ g.nonzero
  have hv' : 0 < 2*ν := by positivity
  have hp : 0 < toll A (2*ν) M := by unfold toll gain; positivity
  have hu : 0 < Three.overhead (|M| *5) A (2*ν) := by unfold Three.overhead;positivity
  obtain ⟨ρ,hr,r1,rT,E⟩ := expand off phys hm x
  refine ⟨(toll A (2*ν) M)⁻¹,_,ρ,inv_pos.mpr hp,hu,hr,rT,?_⟩
  intro d h hd hd' hh hh'
  obtain ⟨b,ex⟩ := E J d h hd' hh hh'
  let U := Jet2 ν ∘ wave p q r
  let S := admissible p q r J x d
  have hi (y : X) (hy : y ∈ S) :
      (U y).1=(U x).1 ∧ |(U y).2-(U x).2| ≤ |M| *5*d^j := by
    obtain ⟨l,s⟩ := g.difference off ν hy.1
    refine ⟨l,?_⟩
    rw [eqM] at s
    change (U x).2 - (U y).2 = M*(mark x-mark y) at s
    rw [abs_sub_comm,s,abs_mul,abs_sub_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (thin hd hy.2) (abs_nonneg _)
  have span (t : ℝ) (ht : t ∈ Icc 0 (d^j/8)) :
      ∃ y ∈ S, (U x).2-(U y).2=M*t := by
    obtain ⟨z,hz,hy,eq⟩ := wide d hd (hd'.trans r1) t ht
    have H := g.diagonal off miss hz ha
    have d0 := (g.difference off ν H).2
    rw [eqM] at d0
    exact ⟨diag z hz,⟨H,hy⟩,d0.trans (congrArg (M*·) eq)⟩
  exact tight (x:=x) hv' hh (pow_pos hd j) ne ex hi span

theorem Active.restore (g : Active p q r) (off : Off p q r) (hm : 12 ≤ m)
    (phys : Physical p q r m ν T w) (x : X) (hit : ∃ a ∈ J, a ∈ orbit p q r) :
    ConstantCost p q r J w x T := by
  obtain ⟨a,ha,ha'⟩ := hit
  obtain ⟨ρ,hr,_,rT,E⟩ := expand off phys hm x
  refine ⟨ρ,hr,rT,fun d h hd hd' hh hh' => ?_⟩
  obtain ⟨_,ex⟩ := E J d h hd' hh hh'
  refine one (x:=x) hh ex ⟨reflMatch J _,by simpa using hd.le⟩ ?_
  intro y hy
  have e := hy.1.2.2.2 a ha
  rw [g.same (g.reality y) ha',g.same (g.reality x) ha'] at e
  obtain ⟨l,k,b,_⟩ := g.atSix y
  obtain ⟨l',k',b',_⟩ := g.atSix x
  rw [l,k,b,l',k',b'] at e
  have eq : mark x = mark y := e.symm
  obtain ⟨L,H⟩ := g.difference off ν hy.1
  rw [eq,sub_self,mul_zero] at H
  exact Prod.ext L (sub_eq_zero.mp H).symm

/-- Arbitrary noncollinear scalene triad off the force. The physical flow is chosen
before the list of sensors. Both prices are attained least counts for path books. -/
theorem connecting (g : Active p q r) (off : Off p q r) (hv : 0 < ν) (hm : 12 ≤ m) :
    ∃ T w, Physical p q r m ν T w ∧
      reg ≠ crit ∧
      (∀ J, Omit p q r J →
        Match J (wave p q r reg) (wave p q r crit) ∧
        Price p q r J w reg 1 T ∧ Price p q r J w crit 2 T) ∧
      (∀ J, (∃ a ∈ J, a ∈ orbit p q r) → ∀ x, ConstantCost p q r J w x T) := by
  obtain ⟨T,w,phys⟩ := g.evolve hv hm
  refine ⟨T,w,phys,?_,fun J miss => ⟨g.diagonal off miss Complex.norm_I norm_one,
    g.price off hv hm phys miss Complex.norm_I 1 regWide regUpper,
    g.price off hv hm phys miss norm_one 2 critWide criticalUpper⟩,
    fun _ hj x => g.restore off hm phys x hj⟩
  intro h
  have eq := congrArg mark h
  norm_num [mark,reg,crit,diag] at eq
end XL.Link
end

-- Source module Necessary
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {p q r : Wave} {ν T : ℝ} {m : ℕ} {w : Curve X} {J : Set (Wave × Wave)}
def LocalBound (p q r : Wave) (J : Set (Wave × Wave)) (w : Curve X) (x : X) :=
  ∃ (B ρ : ℝ), 0 < ρ ∧ ∀ d h : ℝ, 0 < d → d ≤ ρ → 0 < h → h ≤ ρ →
    ∃ k : ℕ, (k:ℝ) ≤ B ∧ allows (admissible p q r J x d) (Target w) h k
theorem diverges {x : X} {j : ℕ} (a : Price p q r J w x j T) :
    ¬ LocalBound p q r J w x := by
  rintro ⟨B,ρ,hp,H⟩
  obtain ⟨l,_,s,hl,_,hs,_,A⟩ := a
  let d := min ρ s
  have hd : 0 < d := lt_min hp hs
  have dr : d ≤ ρ := min_le_left _ _
  have ds : d ≤ s := min_le_right _ _
  let h := min d (l*d^j/(|B|+1))
  have hh : 0 < h := lt_min hd (by positivity)
  have he : h ≤ d := min_le_left _ _
  obtain ⟨n,hn,lo,_⟩ := A d h hd ds hh (he.trans ds)
  obtain ⟨k,hk,bk⟩ := H d h hd dr hh (he.trans dr)
  have L := lo.trans ((Nat.cast_le.mpr (hn.2 (show k ∈ {i | allows _ _ h i} from bk))).trans hk)
  have t := (le_div_iff₀ (by positivity : 0 < |B|+1)).mp
    (show h ≤ l*d^j/(|B|+1) from min_le_right _ _)
  have z : |B|+1 ≤ l*(d^j/h) := by
    rw [← mul_div_assoc,le_div_iff₀ hh,mul_comm];exact t
  linarith [le_abs_self B]

theorem mandatory (g : Active p q r) (off : Off p q r) (hv : 0 < ν) (hm : 12 ≤ m)
    (phys : Physical p q r m ν T w) (hb : LocalBound p q r J w reg) :
    ∃ a ∈ J, a ∈ orbit p q r := by
  by_contra hn
  have miss : Omit p q r J := fun a ha ho => hn ⟨a,ha,ho⟩
  exact diverges (g.price off hv hm phys miss Complex.norm_I 1 regWide regUpper) hb

def reach (a : Wave × Wave) : ℕ := a.1.1.natAbs + a.1.2.natAbs
theorem escape (J : Finset (Wave × Wave)) :
    ∃ p q r, Active p q r ∧ Off p q r ∧ Omit p q r ↑J := by
  let k : ℤ := ((J.sup reach : ℕ) : ℤ)+5
  have h : 5 ≤ k := by unfold k;omega
  have t : (5:ℝ) ≤ k := by exact_mod_cast h
  refine ⟨(k,0),(0,k+1),(-k,-(k+1)),?_,?_,?_⟩
  · constructor
    · ext <;> simp
    · simp [det];constructor <;> linarith
    · simp [energy]; nlinarith
    · simp [energy]; nlinarith
    · simp [energy]; nlinarith
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [force] <;> omega
  · intro a ha ho
    have le : (reach a : ℤ) ≤ k-5 := by
      have u : reach a ≤ J.sup reach := Finset.le_sup (f:=reach) ha
      unfold k;omega
    simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [reach, Prod.fst_neg,Prod.snd_neg] at le <;> omega

theorem noFinite (J : Finset (Wave × Wave)) (hv : 0 < ν) (hm : 12 ≤ m) :
    ∃ p q r T w, Active p q r ∧ Off p q r ∧ Physical p q r m ν T w ∧
    ¬LocalBound p q r ↑J w reg := by
  obtain ⟨p,q,r,g,off,miss⟩ := escape J
  obtain ⟨t,w,phys⟩ := g.evolve hv hm
  exact ⟨_,_,_,_,_,g,off,phys,diverges (g.price off hv hm phys miss Complex.norm_I 1 regWide regUpper)⟩
end XL.Link
end

-- Source module Suffices
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

def swap : Wave × Wave ≃ Wave × Wave := Equiv.prodComm _ _
def sixfold (w : NS.Field) (a : Wave × Wave) :=
  let f := NS.tri energy w w w
  f a + f (swap a) + f (turn a) + f (swap (turn a)) + f (flipQ a) + f (swap (flipQ a))

theorem symSum {w : NS.Field} (hw : decay w) : (∑' a, sixfold w a) = 6 * rawT w := by
  let f := NS.tri energy w w w
  have H : Summable f := triSum NS.ge hw hw hw
  have e (g : Wave × Wave ≃ Wave × Wave) : HasSum (fun a => f (g a)) (rawT w) := by
    exact (g.hasSum_iff).mpr H.hasSum
  have h := (((((H.hasSum.add (e swap)).add (e turn)).add (e (turn.trans swap))).add
      (e flipQ)).add (e (flipQ.trans swap))).tsum_eq
  change (∑' a, sixfold w a) = rawT w + rawT w + rawT w + rawT w + rawT w + rawT w at h
  rw [h];ring

theorem symFormula (w : NS.Field) (p q : Wave) :
    let r := -(p+q)
    sixfold w (p,q) =
    det p q * (energy r*(1/energy p-1/energy q)+energy p*(1/energy q-1/energy r)+
      energy q*(1/energy r-1/energy p))*prod w (p,q) := by
  intro r
  have D (a b : Wave) : det a b = -det b a := by simp [det];ring
  have d1 : det q r = det p q := by unfold r;simp [det];ring
  have d2 : det r p = det p q := by unfold r;simp [det];ring
  have S (a b : Wave) : -(a+b) = -(b+a) := by rw [add_comm]
  change NS.tri energy w w w (p,q)+NS.tri energy w w w (q,p)+NS.tri energy w w w (r,q)+
    NS.tri energy w w w (q,r)+NS.tri energy w w w (p,r)+NS.tri energy w w w (r,p) = _
  have s1 : -(r+q)=p := by unfold r;abel
  have s2 : -(p+r)=q := by unfold r;abel
  have s3 : -(p+q)=r := rfl
  simp only [NS.tri,prod,S q p,S q r,S r p,s1,s2,s3,kernel,D q p,D p r,D r q,d1,d2]
  rw [show w q*w p*w r=w p*w q*w r by ring,show w r*w q*w p=w p*w q*w r by ring,
      show w q*w r*w p=w p*w q*w r by ring,show w p*w r*w q=w p*w q*w r by ring,
      show w r*w p*w q=w p*w q*w r by ring]
  ring

theorem symInactive {p q : Wave} (h : ¬ Active p q (-(p+q))) (w : NS.Field) :
    sixfold w (p,q) = 0 := by
  rw [symFormula]
  by_cases a : det p q = 0
  · rw [a,zero_mul,zero_mul]
  by_cases b : energy p = energy q
  · rw [b];ring
  by_cases c : energy q = energy (-(p+q))
  · rw [c];ring
  by_cases d : energy p = energy (-(p+q))
  · rw [d];ring
  exact False.elim (h ⟨add_neg_cancel _,a,b,c,d⟩)

def Hits (D : Set Wave) (J : Set (Wave × Wave)) :=
  ∀ p ∈ D, ∀ q ∈ D, ∀ r ∈ D, Active p q r → ∃ a ∈ J, a ∈ orbit p q r

theorem sufficient {D : Set Wave} {J : Set (Wave × Wave)} (hits : Hits D J)
    {u v : NS.Field} (h : Match J u v) (ru : RealField u) (rv : RealField v)
    (du : decay u) (dv : decay v) (su : Supported D u) :
    rawT u = rawT v := by
  have sv : Supported D v := fun k hk => norm_eq_zero.mp (by rw [← h.1 k,su k hk,norm_zero])
  have eq : ∀ a, sixfold u a = sixfold v a := by
    rintro ⟨p,q⟩
    by_cases g : Active p q (-(p+q))
    · have hp : prod u (p,q) = prod v (p,q) := by
        by_cases a : p ∈ D
        · by_cases b : q ∈ D
          · by_cases c : -(p+q) ∈ D
            · obtain ⟨i,hi,ho⟩ := hits p a q b _ c g
              have t := h.2.2.2 i hi
              rwa [g.same ru ho,g.same rv ho] at t
            · simp only [prod,su _ c,sv _ c,mul_zero]
          · simp only [prod,su _ b,sv _ b,mul_zero,zero_mul]
        · simp only [prod,su _ a,sv _ a,zero_mul]
      rw [symFormula,symFormula,hp]
    · rw [symInactive g,symInactive g]
  have z : (∑' a, sixfold u a) = ∑' a, sixfold v a := tsum_congr eq
  rw [symSum du,symSum dv] at z
  linarith
end XL.Link
end

-- Source module Universal
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {ν : ℝ} {m : ℕ}
def Solves (m : ℕ) (I ν T R : ℝ) (x : PDE.Space 4) (w : Curve (PDE.Space 4)) :=
  Flow w univ 4 ν T R x ∧ HBound m x R T w ∧
  (∀ y, dist y x ≤ R → w y 0 = smooth 4 m I y) ∧ ∀ y, Strong m (w y)
def free (w : Curve (PDE.Space 4)) (x : PDE.Space 4) (d : ℝ) (J : Set (Wave × Wave))
    (agg : Bool) :=
  {y | dist y x ≤ d ∧ Match J (w y 0) (w x 0) ∧ (agg = true → rawT (w y 0) = rawT (w x 0))}
theorem universal (hv : 0 < ν) (hm : 12 ≤ m) (I : ℝ) (x : PDE.Space 4) :
    ∃ T R w ρ, Solves m I ν T R x w ∧ 0 < ρ ∧ ρ ≤ R ∧ 2*ρ ≤ T ∧
    ∀ d h : ℝ, 0 < d → d ≤ ρ → 0 < h → h ≤ ρ →
    ∀ (J : Set (Wave × Wave)) (agg : Bool),
      (agg = true ∨ ∃ D, Supported D (w x 0) ∧ Hits D J) →
      Least (free w x d J agg) (Target w) h 1 := by
  classical
  obtain ⟨T,R,w,F,H,H0,Hs⟩ := chartFlow (n:=4) (by decide) hm hv I x
  obtain ⟨M,G⟩ := F.sobolev hm H
  let s := liftFlow univ 4 ν w
  let U := fun y => Jet2 ν (w y 0)
  have init (y) (hy : dist y x ≤ R) : NS.hidden 4 (s y) = U y := by
    have e := (G.sol y hy).eqn 0 ⟨le_rfl,F.time.le⟩
    simp only [s,NS.hidden,Modes.obs,e]
    rfl
  let A := fun y => report 4 (s y)
  let r0 := fun y => fun _ : Fin 3 => if A y = A x then (0:ℝ) else 1
  have eq (y : PDE.Space 4) (_ : dist y x ≤ R) (he : r0 y = r0 x) : report 4 (s y) = report 4 (s x) := by
    have hy := congrFun he 0
    by_contra hn
    change A y ≠ A x at hn
    simp [r0,hn] at hy
  obtain ⟨ρ,hp,E⟩ := expansion G (by decide) init eq
  let b := min R (min ρ (T/2))
  have bp : 0 < b := lt_min F.radius (lt_min hp (half_pos F.time))
  have br : b ≤ R := min_le_left _ _
  have lt : b ≤ min ρ (T/2) := min_le_right _ _
  have bs := lt.trans (min_le_left _ _)
  refine ⟨T,R,w,b,⟨F,H,H0,Hs⟩,bp,br,by linarith [lt.trans (min_le_right _ _)],?_⟩
  intro d h hd hd' hh hh' J agg accept
  let S := free w x d J agg
  have hx : x ∈ S := ⟨by simpa using hd.le,reflMatch _ _,fun _ => rfl⟩
  have sub (y) (hy : y ∈ S) : y ∈ fiber r0 x d := by
    have he : A y = A x := by
      change Readings 4 (w y 0) = Readings 4 (w x 0)
      simp only [Readings,inject,hy.2.1.2.1,sameMom hy.2.1.1]
    exact ⟨by simp [r0,he],hy.1⟩
  have ex := E d h (hd'.trans bs) hh (hh'.trans bs)
  have oneU : ∀ y ∈ S, U y = U x := by
    intro y hy
    have t0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,F.time.le⟩
    have ok (z) (hz : z ∈ S) := (hz.1.trans hd').trans br
    have bw (z) (hz : z ∈ S) : Bound M (w z 0) := (G.sol z (ok z hz)).u0 0 t0
    have real (z) (hz : z ∈ S) := F.real z (ok z hz) 0 t0
    have Ht : rawT (w y 0) = rawT (w x 0) := by
      rcases accept with ha|⟨D,sup,hits⟩
      · exact hy.2.2 ha
      · have sy : Supported D (w y 0) := fun k hk =>
          norm_eq_zero.mp (by rw [hy.2.1.1 k,sup k hk,norm_zero])
        exact sufficient hits hy.2.1 (real y hy) (real x hx) (bw y hy).dec (bw x hx).dec sy
    have V (z) (hz : z ∈ S) : (U z).2 = ((4:ℤ):ℝ)^4*inject 4 (w z 0) +
        rawT (w z 0) - 2*ν*moment squareW (w z 0) :=
      balP (bw z hz) (real z hz) (F.supp z (ok z hz) 0 t0) (F.mean z (ok z hz) 0 t0) (by decide) ν
    refine Prod.ext (sameI hy.2.1 ν) ?_
    rw [V y hy,V x hx,Ht,sameMom hy.2.1.1,inject,inject,hy.2.1.2.1]
  exact one hh (S:=S) (Y:=Target w) (U:=U) (a:=((4:ℤ):ℝ)^2) (v:=2*ν)
    (b:=basePath 4 ν s x) (fun y hy => ex y (sub y hy)) hx oneU
end XL.Link
end

-- Source module Anchors
namespace Anchor
abbrev Edge := ℤ × ℤ
def valid (e : Edge) := 0 < e.1 ∧ e.2 ≠ 2
def neutral (e : Edge) := e = (4,0) ∨ e = (4,4)
def separated (e d : Edge) := 2*e.1 ≠ d.1 ∧ 2*d.1 ≠ e.1
def vert (e v : Edge) := v=e ∨ v=(e.1,e.2-4)
def uses (e d u : Edge) := vert e u ∨ vert d u
def clean (e d : Edge) :=
  ∀ a b c, uses e d a → uses e d b → uses e d c → a ≠ b → a+b ≠ c
theorem noCollision {e d : Edge} (he : valid e) (hd : valid d) (sep : separated e d)
    {a b c : Edge} (ha : uses e d a) (hb : uses e d b) (hc : uses e d c) : a+b ≠ c := by
  intro eq
  simp only [uses,vert,Prod.ext_iff,Prod.fst_add,valid,separated] at *
  omega
theorem twoChoices {e : Edge} (he : valid e) :
    clean e (4,0) ∨ clean e (4,4) := by
  have aux (t : ℤ) (ht : t=0 ∨ t=4) (he2 : e.1 = 2 →
        2*e.2-4 ≠ t ∧ 2*e.2-4 ≠ t-4)
      (he8 : e.1 = 8 → 2*t-4 ≠ e.2 ∧ 2*t-4 ≠ e.2-4) : clean e (4,t) := by
    intro a b c ha hb hc h eq
    simp only [ne_eq,uses,vert,Prod.ext_iff,Prod.fst_add,Prod.snd_add,valid] at *
    omega
  by_cases h : (e.1 = 2 ∧ 2*e.2-4 = -4) ∨ (e.1 = 8 ∧ (-4 = e.2 ∨ -4 = e.2-4))
  · right
    apply aux 4 (Or.inr rfl) <;> unfold valid at he <;> omega
  · left
    apply aux 0 (Or.inl rfl) <;> unfold valid at he <;> omega
theorem clique {a b c : Edge} (ha : valid a) (_hb : valid b) (hc : valid c) :
    separated a b ∨ separated a c ∨ separated b c := by
  unfold separated
  unfold valid at *
  omega
theorem exceptional {a b c : Edge} (ha : valid a) (hb : valid b) (hc : valid c)
    (_n : ¬neutral a) (ab : ¬separated a b) (ac : ¬separated a c)
    (bc : separated b c → neutral b ∧ neutral c) (h : b ≠ c) :
    clean a b ∨ clean a c := by
  obtain ⟨hb',hc'⟩ := bc ((clique ha hb hc).resolve_left ab |>.resolve_left ac)
  rcases hb' with rfl|rfl <;> rcases hc' with rfl|rfl
  · exact False.elim (h rfl)
  · exact twoChoices ha
  · exact (twoChoices ha).symm
  · exact False.elim (h rfl)
end Anchor

-- Source module Budget
namespace Anchor
set_option maxHeartbeats 600000
def anchors : Finset Edge := {(4,0),(4,4)}
theorem member {a} : a ∈ anchors ↔ neutral a := by simp [anchors,neutral]
def edges (K : ℕ) := Finset.Icc (1:ℤ) K ×ˢ ((Finset.Icc (4-(K:ℤ)) K).erase 2)
theorem edgeCount {K : ℕ} (h : 4 ≤ K) : (edges K).card = K*(2*K-4) := by
  rw [edges,Finset.card_product,Finset.card_erase_of_mem (by rw [Finset.mem_Icc];omega),
    Int.card_Icc,Int.card_Icc]
  congr 1 <;> omega
theorem activeCount {K : ℕ} (h : 4 ≤ K) : (edges K \ anchors).card = K*(2*K-4)-2 := by
  have H : anchors ⊆ edges K := by
    intro e he
    rcases member.mp he with rfl|rfl <;> simp [edges] <;> omega
  rw [Finset.card_sdiff_of_subset H,edgeCount h,show anchors.card=2 by decide]
theorem weight (x j : ℤ) (hx : 0 < x) (h : j ≠ 2) :
    (x^2+j^2 ≠ x^2+(j-4)^2) ∧
    ((x^2+j^2 = 16 ∨ x^2+(j-4)^2 = 16) ↔ neutral (x,j)) := by
  have L (y : ℤ) : x^2+y^2 = 16 ↔ x=4 ∧ y=0 := by
    constructor
    · intro he
      have u : x ≤ 4 := by nlinarith [sq_nonneg y]
      have l : -4 ≤ y := by nlinarith [sq_nonneg x]
      have v : y ≤ 4 := by nlinarith [sq_nonneg x]
      interval_cases x <;> interval_cases y <;> norm_num at *
    · rintro ⟨rfl,rfl⟩;norm_num
  constructor
  · intro eq
    exact h (by linarith)
  · rw [L,L];simp only [neutral,Prod.mk.injEq];omega
/-- Combinatorial part only. Missed separated pairs and clean pairs have
different costs if the decoder has paid for inactive off-force products. -/
theorem budget (S : Finset Edge) (extra : ℕ)
    (ok : ∀ a ∈ S, valid a)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → separated a b → neutral a ∧ neutral b)
    (plain : extra=0 → ∀ a ∈ S, ∀ b ∈ S, a ≠ b → clean a b → neutral a ∧ neutral b) :
    S.card ≤ 2+extra := by
  have triple (a b c : Edge) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      neutral a ∧ neutral b ∨ neutral a ∧ neutral c ∨ neutral b ∧ neutral c := by
    rcases clique (ok _ ha) (ok _ hb) (ok _ hc) with s|s|s
    · exact Or.inl (sep _ ha _ hb ab s)
    · exact Or.inr (Or.inl (sep _ ha _ hc ac s))
    · exact Or.inr (Or.inr (sep _ hb _ hc bc s))
  by_cases small : S.card ≤ 2
  · omega
  have pick : ∃ t ∈ S, ¬neutral t := by
    by_contra! h
    have H : S ⊆ anchors := fun t ht => member.mpr (h t ht)
    exact small ((Finset.card_le_card H).trans (by decide))
  obtain ⟨u,hu,nu⟩ := pick
  have wide : S ⊆ insert u anchors := by
    intro y hy
    by_cases uy : y = u
    · exact Finset.mem_insert.mpr (.inl uy)
    have z : ∃ t ∈ S, t ∉ ({u,y} : Finset Edge) :=
      Finset.exists_mem_notMem_of_card_lt_card (Finset.card_le_two.trans_lt (lt_of_not_ge small))
    obtain ⟨v,hv,hn⟩ := z
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have t := triple u y v hu hy hv (Ne.symm uy) (Ne.symm hn.1) (Ne.symm hn.2)
    exact Finset.mem_insert.mpr (.inr (member.mpr ((t.resolve_left (fun H => nu H.1) |>.resolve_left (fun H => nu H.1)).1)))
  have cap : (insert u anchors).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by decide)
  have cost : S.card ≤ 3 := (Finset.card_le_card wide).trans cap
  by_cases h : extra=0
  · have eq := Finset.eq_of_subset_of_card_le wide (by omega)
    have h0 : (4,0) ∈ S := by rw [eq];simp [anchors]
    have h4 : (4,4) ∈ S := by rw [eq];simp [anchors]
    rcases twoChoices (ok _ hu) with e|e
    · exact False.elim (nu (plain h u hu _ h0 (fun k => nu (.inl k)) e).1)
    · exact False.elim (nu (plain h u hu _ h4 (fun k => nu (.inr k)) e).1)
  · omega
end Anchor

-- Source module Compensate
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open Filter Topology
def other (a b t : ℝ) := (a/b)*(1-root t)
def response (a b c d t : ℝ) := c*t+d*root (other a b t)
theorem responseSlope (a b c d : ℝ) : HasDerivAt (response a b c d) c 0 := by
  have H (f : ℝ → ℝ) (l : ℝ) (hf : HasDerivAt f l 0) (h0 : f 0 = 0) :
      HasDerivAt (fun t => root (f t)) 0 0 := by
    have e := ((hf.pow 2).const_sub 1).sqrt (by simp [h0])
    simpa [root,h0] using e
  have h : HasDerivAt root 0 0 := H id 1 (hasDerivAt_id 0) rfl
  have k : HasDerivAt (other a b) 0 0 := by
    simpa [other] using! (h.const_sub 1).const_mul (a/b)
  have p := H _ _ k (by simp [other,root])
  simpa [response] using! (((hasDerivAt_id' (0:ℝ)).const_mul c).add (p.const_mul d))

theorem compensation (a b c d : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∀ᶠ t : ℝ in 𝓝 0, (root t)^2 + t^2 = 1 ∧
       (other a b t)^2 + (root (other a b t))^2 = 1 ∧
       a*root t+b*other a b t=a) ∧
    ∀ B : Finset ℝ, ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), response a b c d t ∉ B := by
  constructor
  · have near : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1-t^2 :=
      (continuous_const.sub (continuous_id.pow 2)).continuousAt.eventually
        (lt_mem_nhds (by norm_num : (0:ℝ) < 1-(0:ℝ)^2))
    have ev : Tendsto (other a b) (𝓝 0) (𝓝 0) := by
      have h : Continuous (other a b) := by unfold other root;fun_prop
      simpa [ContinuousAt,other,root] using h.continuousAt (x:=0)
    filter_upwards [near,ev.eventually near] with t t0 u0
    refine ⟨?_,?_,?_⟩
    · rw [root,Real.sq_sqrt t0.le];ring
    · rw [root,Real.sq_sqrt u0.le];ring
    · unfold other;field_simp;ring
  · intro B
    induction B using Finset.induction_on with
    | empty => simp
    | @insert z B _ ih =>
      have e : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), response a b c d t ≠ z :=
        (responseSlope a b c d).eventually_ne hc
      filter_upwards [ih,e] with t h ht
      simp [ht,h]
end XL.Link
end

-- Source module Obstruction
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open Filter Topology
variable {B : Type} {S : Set B} {U : B → Pair} {Y : B → Code.Path} {a v : ℝ}
def UniformBooks (S : Set B) (Y : B → Code.Path) :=
  ∃ (k : ℕ) (s : ℝ), 0 < s ∧ ∀ h : ℝ, 0 < h → h ≤ s → allows S Y h k

theorem finiteNecessary (hv : 0 < v)
    (ex : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ b, Expansion S Y U a v h b)
    (hb : UniformBooks S Y) : ((fun x => (U x).2) '' S).Finite := by
  classical
  by_contra h
  obtain ⟨k,s,hs,G⟩ := hb
  obtain ⟨t,sub,sz⟩ := Set.Infinite.exists_subset_card_eq h (k+1)
  have gaps : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : t, ∀ j : t,
      i ≠ j → 2*(gain a v*h) < |i.val-j.val| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i=j
    · simp [ne]
    have l : 0 < |i.val-j.val| := abs_pos.mpr (sub_ne_zero.mpr (fun e => ne (Subtype.ext e)))
    have e : Continuous fun h : ℝ => 2*(gain a v*h) := by fun_prop
    have d : ∀ᶠ h in 𝓝 (0:ℝ), 2*(gain a v*h) < |i.val-j.val| :=
      e.continuousAt.eventually (gt_mem_nhds (by simpa using l : 2*(gain a v*0) < |i.val-j.val|))
    exact (eventually_nhdsWithin_of_eventually_nhds d).mono fun _ q _ => q
  have ran : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc 0 s := Ioc_mem_nhdsGT hs
  obtain ⟨h,hh,⟨b,e⟩,sep⟩ := (ran.and (ex.and gaps)).exists
  obtain ⟨D,H⟩ := G h hh.1 hh.2
  have approx (i : t) : ∃ j, |i.val-(readout b a v h (D j h)).2| ≤ gain a v*h := by
    obtain ⟨x,hx,eq⟩ := sub i.property
    obtain ⟨j,hj⟩ := H x hx
    have h0 : h ∈ Icc h (2*h) := ⟨le_rfl,by linarith [hh.1]⟩
    obtain ⟨l,r⟩ := (decode hv hh.1 (e x hx h h0) (hj h h0)).2
    change (U x).2 = i.val at eq
    exact ⟨j,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose f F using approx
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have e1 := F i
    rw [eq] at e1
    have le := abs_sub_le i.val (readout b a v h (D (f j) h)).2 j.val
    rw [abs_sub_comm (readout b a v h (D (f j) h)).2 j.val] at le
    linarith [F j,sep i j ne]
  have z := Fintype.card_le_of_injective f inj
  simp [sz] at z

theorem forcedObstruction (hv : 0 < v)
    (ex : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ base, Expansion S Y U a v h base)
    (A B₀ C D E : ℝ) (hb : B₀ ≠ 0) (hc : C ≠ 0)
    (realize : ∀ᶠ t : ℝ in 𝓝 0, root t ^ 2 + t^2=1 →
       other A B₀ t ^ 2 + root (other A B₀ t)^2=1 → A*root t+B₀*other A B₀ t=A →
       ∃ x ∈ S, (U x).2 = E + C*t+D*root (other A B₀ t)) :
    ¬ UniformBooks S Y := by
  intro H
  obtain ⟨s,hs⟩ := (finiteNecessary hv ex H).exists_finset_coe
  obtain ⟨ev,out⟩ := compensation A B₀ C D hb hc
  have both := eventually_nhdsWithin_of_eventually_nhds (s:={(0:ℝ)}ᶜ) (ev.and realize)
  obtain ⟨t,⟨⟨p,q,r⟩,e⟩,bad⟩ := (both.and (out (s.image (fun z => z-E)))).exists
  obtain ⟨x,hx,e⟩ := e p q r
  have mem : (U x).2 ∈ (s:Set ℝ) := hs.symm ▸ (show (U x).2 ∈ (fun x => (U x).2) '' S from ⟨x,hx,rfl⟩)
  apply bad
  exact Finset.mem_image.mpr ⟨_,mem,by dsimp only [response];linarith⟩
end XL.Link
end

-- Source module Normalization
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000


theorem corrected {w : NS.Field} {C : ℝ} (ν : ℝ) (hw : Bound C w)
    (hr : RealField w) (hz : w 0 = 0) :
    let F := (w (force 4)).re
    let dF := (rhs univ 4 ν w (force 4)).re
    let U := Jet2 ν w
    let Q := moment squareW w
    U.2 = -64*F+rawT w-2*ν*Q ∧
    2*U.2 = -128*F+2*rawT w-2*ν*(2*Q) ∧
    16*U.1-2*ν*U.2 = 2*ν^2*(2*Q)+128*ν*F-4*dF-ν*(2*rawT w) := by
  dsimp only [Jet2]
  rw [balP hw hr (fun k h => False.elim (h (mem_univ _))) hz (by decide) ν]
  norm_num [inject]
  repeat' apply And.intro
  all_goals ring

theorem badControl (ν F Q dF T : ℝ) (hv : 0 < ν) (hf : F ≠ 0) :
    2*ν^2*Q+64*ν*F-4*dF-ν*T ≠ 2*ν^2*Q+128*ν*F-4*dF-ν*T := by
  intro e
  apply mul_ne_zero hv.ne' hf
  linarith

theorem simpleWitness :
    Active (1,0) (0,2) (-1,-2) ∧ Off (1,0) (0,2) (-1,-2) := by
  constructor
  · constructor
    · ext <;> norm_num
    all_goals norm_num [det,energy]
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [force]

theorem differenceWitness :
    Active (1,1) (1,-3) (-2,2) ∧ Off (1,1) (1,-3) (-2,2) ∧
    ((1,1) : Wave) - (1,-3) = force 4 := by
  refine ⟨?_,?_,?_⟩
  · constructor
    · ext <;> norm_num
    all_goals norm_num [det,energy]
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [force]
  · ext <;> norm_num [force]
end XL.Link
end

-- Source module Lift
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open Anchor Filter Topology
def below (e : Wave) : Wave := (e.1,e.2-4)
def cut (e v : Wave) (z : ℂ) : ℂ :=
  if v.1=e.1 ∧ e.2 ≤ v.2 ∧ (v.2-e.2)%4=0 then z else 1

theorem cutRatio (e v : Wave) {z : ℂ} (hz : ‖z‖=1) :
    cut e v z * conj (cut e (below v) z) = if v=e then z else 1 := by
  have H : z*conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];norm_num
  unfold cut
  repeat' split
  all_goals simp only [below, Prod.ext_iff] at *
  all_goals first | omega | simp

def phase (e d v : Wave) (a b : ℂ) := cut e v a * cut d v b
theorem phaseRatio (e d v : Wave) {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    phase e d v a b * conj (phase e d (below v) a b) =
    (if v=e then a else 1)*(if v=d then b else 1) := by
  rw [← cutRatio e v ha,← cutRatio d v hb,phase,phase,map_mul];ring

theorem phaseUnit (e d v : Wave) {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    ‖phase e d v a b‖=1 := by
  unfold phase cut
  split_ifs <;> simp [ha,hb]

def enc (s t : ℝ) : ℂ := ⟨s,t⟩
theorem encUnit {s t : ℝ} (h : s^2+t^2=1) : ‖enc s t‖=1 := by
  have e : ‖enc s t‖^2 = 1 := by rw [Complex.sq_norm];simpa [Complex.normSq_apply,enc,pow_two] using (show s*s+t*t=1 by nlinarith)
  nlinarith [norm_nonneg (enc s t)]

theorem liftRatios (e d : Wave) (ne : e ≠ d) (A B : ℝ) (hb : B ≠ 0) :
    ∃ V : ℝ → Wave → ℂ, (∀ v, Continuous (fun t => V t v)) ∧
      ∀ᶠ t : ℝ in 𝓝 0,
        (∀ v, ‖V t v‖=1) ∧
        (V t e * conj (V t (below e)) = enc (root t) t) ∧
        (V t d * conj (V t (below d)) = enc (other A B t) (root (other A B t))) ∧
        (∀ v, v ≠ e → v ≠ d → V t v * conj (V t (below v)) = 1) ∧
        A*(V t e * conj (V t (below e))).re+B*(V t d * conj (V t (below d))).re=A := by
  let a := fun t => enc (root t) t
  let b := fun t => enc (other A B t) (root (other A B t))
  refine ⟨fun t v => phase e d v (a t) (b t),?_,?_⟩
  · have c : Continuous (fun p : ℝ × ℝ => enc p.1 p.2) := by
      exact Complex.continuous_ofReal.comp continuous_fst |>.add
        ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_const (y:=Complex.I))) |>.congr
        (fun p => by apply Complex.ext <;> simp [enc])
    have ca : Continuous a := c.comp (show Continuous (fun t => (root t,t)) by unfold root;fun_prop)
    have cb : Continuous b := c.comp (show Continuous (fun t => (other A B t,root (other A B t))) by unfold other root;fun_prop)
    intro v
    have piece (w : Wave) (u : ℝ → ℂ) (hu : Continuous u) :
        Continuous (fun t => cut w v (u t)) := by
      unfold cut
      by_cases h : v.1=w.1 ∧ w.2 ≤ v.2 ∧ (v.2-w.2)%4=0
      · simp_rw [ite_eq_left h]; exact hu
      · simp_rw [ite_eq_right h]; exact continuous_const
    exact (piece e a ca).mul (piece d b cb)
  · filter_upwards [(compensation A B 1 0 hb one_ne_zero).1] with t ht
    have ha : ‖a t‖=1 := encUnit ht.1
    have hb' : ‖b t‖=1 := encUnit ht.2.1
    refine ⟨fun v => phaseUnit _ _ _ ha hb',?_,?_,?_,?_⟩
    · simp [phaseRatio _ _ _ ha hb',ne,a]
    · simp [phaseRatio _ _ _ ha hb',ne.symm,b]
    · intro v ve vd; simp [phaseRatio _ _ _ ha hb',ve,vd]
    · simp only [phaseRatio _ _ _ ha hb']
      simpa [ne,ne.symm,a,b,enc] using ht.2.2
end XL.Link
end

-- Source module CurveTest
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000


open Filter Topology
def localSet (f : ℝ → NS.Field) (J : Set (Wave × Wave)) (δ : ℝ) :=
  {y : ℝ | Match J (f y) (f 0) ∧ dist y 0 ≤ δ}

theorem obstructionPDE {m : ℕ} {ν a : ℝ} (hv : 0 < ν) (hm : 12 ≤ m)
    {f : ℝ → NS.Field} (data : Data m a f) (J : Set (Wave × Wave))
    (A B C D E : ℝ) (hb : B ≠ 0) (hc : C ≠ 0)
    (trace : ∀ᶠ t : ℝ in 𝓝 0, Match J (f t) (f 0) ∧ rawT (f t)=E+response A B C D t) :
    ∃ (T : ℝ) (w : Curve ℝ), 0 < T ∧ (∀ t, w t 0 = f t ∧ Strong m (w t)) ∧
      Flow w univ 4 ν T 1 0 ∧ HBound m 0 1 T w ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
        ¬UniformBooks (localSet f J δ) (Target w) := by
  classical
  obtain ⟨T,w,ht,c,b,rr,_,z,i,e⟩ := solve (n:=4) (by decide) hv hm data
  have F : Flow w univ 4 ν T 1 0 :=
    ⟨ht,one_pos,fun k => (c k).continuousOn,fun y _ t _ => rr y t,fun y _ t _ => z y t,
    fun _ _ _ _ _ hp => False.elim (hp (mem_univ _)),fun y _ => e y⟩
  have H : HBound m 0 1 T w := ⟨_,fun y _ t _ s => b.sob y t s⟩
  refine ⟨T,w,ht,fun t => ⟨i t,strong b c t⟩,F,H,?_⟩
  obtain ⟨M,G⟩ := F.sobolev hm H
  let s := liftFlow univ 4 ν w
  let U := fun t => Jet2 ν (f t)
  have init (y) (hy : dist y 0 ≤ 1) : NS.hidden 4 (s y) = U y := by
    have e0 := (G.sol y hy).eqn 0 ⟨le_rfl,ht.le⟩
    have iy : (s y).w 0 = f y := i y
    change (s y).v 0 = rhs univ 4 ν ((s y).w 0) at e0
    simp only [NS.hidden,Modes.obs,e0,iy,U,Jet2]
  let r := fun y => fun _ : Fin 3 => if Match J (f y) (f 0) then (0:ℝ) else 1
  have fix (y) (_ : dist y 0 ≤ 1) (he : r y = r 0) :
      report 4 (s y) = report 4 (s 0) := by
    have h : Match J (f y) (f 0) := by
      by_contra hn
      have hy := congrFun he 0
      simp [r,hn,reflMatch] at hy
    have iy (t) : (s t).w 0 = f t := i t
    simp only [report,Modes.obs,iy,inject,h.2.1,sameMom h.1]
  obtain ⟨ρ,hp,L⟩ := expansion G (by decide) init fix
  refine ⟨ρ,hp,fun δ hd hd' => ?_⟩
  have ex : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ base, Expansion (localSet f J δ) (Target w) U
      (((4:ℤ):ℝ)^2) (2*ν) h base := by
    filter_upwards [Ioc_mem_nhdsGT hp] with h hh
    refine ⟨basePath 4 ν s 0,fun y hy => L δ h hd' hh.1 hh.2 y ⟨?_,hy.2⟩⟩
    simp [r,hy.1,reflMatch]
  refine forcedObstruction (by positivity) ex A B C D
    (E-64*(f 0 (force 4)).re-2*ν*moment squareW (f 0)) hb hc ?_
  filter_upwards [trace,Metric.ball_mem_nhds (0:ℝ) hd] with t h ht0
  refine fun _ _ _ => ⟨t,⟨h.1,(Metric.mem_ball.mp ht0).le⟩,?_⟩
  have bound : Bound a (f t) := fun k =>
    (mul_le_mul_of_nonneg_left (wle (m:=m) (j:=3) (by omega) k) (norm_nonneg _)).trans
      ((data.sob t).le k)
  have eq := (corrected ν bound (data.real t) (data.mean t)).1
  unfold U
  rw [eq,h.2,h.1.2.1,sameMom h.1.1,response]
  ring
end XL.Link
end

-- Source module Threshold
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open Anchor Filter Topology
def injEdge (e : Wave) := det e (-(below e))*(1/energy e - 1/energy (below e))
def fluxEdge (e : Wave) :=
  2*injEdge e*(16-energy e)*(16-energy (below e))/16

theorem edgeWeights {e : Wave} (he : valid e) :
    injEdge e ≠ 0 ∧ (fluxEdge e = 0 ↔ neutral e) := by
  obtain ⟨x,j⟩ := e
  change 0 < x ∧ j ≠ 2 at he
  obtain ⟨hne,h0⟩ := Anchor.weight x j he.1 he.2
  have xv : (0:ℝ) < x := by exact_mod_cast he.1
  have diff : energy (x,j) ≠ energy (below (x,j)) := by
    simp only [energy,below];exact_mod_cast hne
  have det0 : det (x,j) (-(below (x,j))) = -4*x := by simp [det,below];ring
  have h : injEdge (x,j) ≠ 0 := by
    unfold injEdge
    rw [det0,one_div,one_div]
    exact mul_ne_zero (mul_ne_zero (by norm_num) xv.ne') (sub_ne_zero.mpr (mt inv_inj.mp diff))
  refine ⟨h,?_⟩
  have eq : energy (x,j)=16 ∨ energy (below (x,j))=16 ↔ neutral (x,j) := by
    rw [← h0];simp only [energy,below];norm_cast
  rw [← eq,fluxEdge]
  simp [h,sub_eq_zero]
  constructor <;> rintro (a|a) <;> first | exact Or.inl a.symm | exact Or.inr a.symm

theorem edgeFormula {e : Wave} (he : valid e) :
    let a := energy e
    let b := energy (below e)
    fluxEdge e = -2 * det e (-(below e)) * (Flux.numerator a b 16 / (a*b*16)) := by
  have hn : e ≠ 0 := fun h => by rw [h] at he;exact (lt_irrefl (0:ℤ)) he.1
  have hs : below e ≠ 0 := fun h => he.1.ne (congrArg Prod.fst h).symm
  have a : energy e ≠ 0 := by linarith [energyOne hn]
  have b : energy (below e) ≠ 0 := by linarith [energyOne hs]
  dsimp only [fluxEdge,injEdge]
  rw [Flux.alternating]
  field_simp
  ring

theorem conditionalThreshold {m K : ℕ} {ν : ℝ} (hv : 0 < ν) (hm : 12 ≤ m)
    (hk : 4 ≤ K) (J : Set (Wave × Wave)) (paid : Finset Edge) (extra : ℕ)
    (U : ∀ (f : ℝ → NS.Field) (a T : ℝ) (w : Curve ℝ), Data m a f →
      (∀ y, Supported {v : Wave | v.1.natAbs ≤ K ∧ v.2.natAbs ≤ K} (f y)) →
      (∀ t, w t 0 = f t ∧ Strong m (w t)) →
      Flow w univ 4 ν T 1 0 → HBound m 0 1 T w →
      ∃ r : ℝ, 0 < r ∧ UniformBooks (localSet f J r) (Target w))
    (trace : ∀ e ∈ edges K \ paid, ∀ d ∈ edges K \ paid, e ≠ d → ¬neutral e →
      (separated e d ∨ (extra=0 ∧ clean e d)) →
      ∃ (f : ℝ → NS.Field) (a E : ℝ), Data m a f ∧
      (∀ y, Supported {v : Wave | v.1.natAbs ≤ K ∧ v.2.natAbs ≤ K} (f y)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, Match J (f t) (f 0) ∧
        rawT (f t) = E + response (injEdge e) (injEdge d) (fluxEdge e) (fluxEdge d) t) :
    (edges K \ anchors).card ≤ paid.card + extra := by
  let S := edges K \ paid
  have ok : ∀ e ∈ S, valid e := by
    intro e he
    have H := (Finset.mem_sdiff.mp he).1
    simp only [edges,Finset.mem_product,Finset.mem_erase,Finset.mem_Icc] at H
    exact ⟨by omega,H.2.1⟩
  have block (e) (he : e ∈ S) (d) (hd : d ∈ S) (ne : e ≠ d)
      (bad : separated e d ∨ (extra=0 ∧ clean e d)) : neutral e := by
    by_contra hn
    obtain ⟨f,a,E,D,sup,h⟩ := trace e he d hd ne hn bad
    obtain ⟨T,w,_,sol,F,H,ρ,hρ,no⟩ := obstructionPDE hv hm D J _ _ _ _ E
      (edgeWeights (ok d hd)).1 (mt (edgeWeights (ok e he)).2.mp hn) h
    obtain ⟨r,hr,k,s,hs,G⟩ := U f a T w D sup sol F H
    apply no (min r ρ) (lt_min hr hρ) (min_le_right _ _)
    refine ⟨k,s,hs,fun h hh hl => ?_⟩
    obtain ⟨book,B⟩ := G h hh hl
    exact ⟨book,fun y hy => B y ⟨hy.1,hy.2.trans (min_le_left _ _)⟩⟩
  have count : S.card ≤ 2+extra := by
    apply Anchor.budget S extra ok
    · intro e he d hd ne sep
      exact ⟨block e he d hd ne (.inl sep),block d hd e he ne.symm (.inl ⟨sep.2,sep.1⟩)⟩
    · intro h e he d hd ne cl
      have sym : clean d e := by simpa only [clean,uses,or_comm] using cl
      exact ⟨block e he d hd ne (.inr ⟨h,cl⟩),block d hd e he ne.symm (.inr ⟨h,sym⟩)⟩
  have sub : edges K ⊆ S ∪ paid := by
    intro e h
    by_cases v : e ∈ paid
    · exact Finset.mem_union.mpr (.inr v)
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨h,v⟩))
  have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [edgeCount hk] at b
  rw [activeCount hk]
  omega
end XL.Link
end

-- Source module Triangle
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

structure Triangle (p q r : Wave) : Prop where
  closed : p+q+r=0
  nz : det p q ≠ 0

variable {p q r : Wave}
theorem Triangle.tags (g : Triangle p q r) :
    cr p q ≠ 0 ∧ tag p q (p) = (1)*cr p q ∧
    tag p q (q) = (3)*cr p q ∧
    tag p q (r) = (-4)*cr p q ∧
    tag p q (-p) = (-1)*cr p q ∧
    tag p q (-q) = (-3)*cr p q ∧
    tag p q (-r) = (4)*cr p q := by
  have hr : r = -(p+q) := by exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact g.closed)
  have H := g.nz
  unfold det at H
  refine ⟨?_,?_⟩
  · unfold cr; exact_mod_cast H
  · rw [hr];simp only [tag,cr,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem auxTagNeg (p q a : Wave) : tag p q (-a) = -tag p q a := by
  simp [tag,cr];ring

theorem Triangle.distinct (g : Triangle p q r) :
    p ≠ q ∧ p ≠ r ∧ p ≠ -p ∧ p ≠ -q ∧ p ≠ -r ∧ p ≠ 0 ∧ q ≠ r ∧ q ≠ -p ∧ q ≠ -q ∧ q ≠ -r ∧ q ≠ 0 ∧ r ≠ -p ∧ r ≠ -q ∧ r ≠ -r ∧ r ≠ 0 ∧ -p ≠ -q ∧ -p ≠ -r ∧ -p ≠ 0 ∧ -q ≠ -r ∧ -q ≠ 0 ∧ -r ≠ 0 := by
  obtain ⟨h,a,b,c,d,e,f⟩ := g.tags
  have z : tag p q 0 = 0 := by simp [tag,cr]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (?_ ))))))))))))))))))))
  all_goals intro he;have := congrArg (tag p q) he; omega

theorem Triangle.sums (g : Triangle p q r) :
    -(p+q) = r ∧
    -(p+r) = q ∧
    -(q+p) = r ∧
    -(q+r) = p ∧
    -(r+p) = q ∧
    -(r+q) = p ∧
    -(-p+-q) = -r ∧
    -(-p+-r) = -q ∧
    -(-q+-p) = -r ∧
    -(-q+-r) = -p ∧
    -(-r+-p) = -q ∧
    -(-r+-q) = -p := by
  have hr : r = -(p+q) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact g.closed)
  rw [hr]
  repeat' constructor
  all_goals abel

theorem Triangle.same (g : Triangle p q r) {w : Field} (hw : RealField w)
    {a : Wave × Wave} (ha : a ∈ orbit p q r) : prod w a = (w p*w q*w r).re := by
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11⟩ := g.sums
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at ha
  have eq (a b c : ℂ) : (conj a*conj b*conj c).re=(a*b*c).re := by
    rw [← map_mul,← map_mul,Complex.conj_re]
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [prod,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,hw p,hw q,hw r,eq]
  all_goals congr 1; ring

theorem Triangle.sumOrbit (g : Triangle p q r) (F : Wave × Wave → ℝ) :
    (∑ a ∈ orbit p q r, F a) = F (p,q)+F (p,r)+F (q,p)+F (q,r)+F (r,p)+F (r,q)+F (-p,-q)+F (-p,-r)+F (-q,-p)+F (-q,-r)+F (-r,-p)+F (-r,-q) := by
  obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩ := g.distinct
  simp [orbit,Finset.sum_insert,d0,d1,d2,d3,d4,d6,d7,d8,d9,d11,d12,d13,d15,d16,d18,add_assoc]

theorem Triangle.mass (g : Triangle p q r) : massT p q r = -2 * det p q * (Flux.numerator (energy p) (energy q) (energy r)/(energy p*energy q*energy r)) := by
  obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩ := g.distinct
  have a : energy p ≠ 0 := by linarith [energyOne d5]
  have b : energy q ≠ 0 := by linarith [energyOne d10]
  have c : energy r ≠ 0 := by linarith [energyOne d14]
  have hr : r = -(p+q) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact g.closed)
  have dn (x y : Wave) : det (-x) (-y) = det x y := by simp [det]
  have da (x y : Wave) : det x y = -det y x := by simp [det];ring
  have dp : det q r = det p q := by rw [hr];simp [det];ring
  have dr : det r p = det p q := by rw [hr];simp [det];ring
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11⟩ := g.sums
  have z : massT p q r =
      -2 * det p q * (Flux.numerator (energy p) (energy q) (energy r)/(energy p*energy q*energy r)) := by
    rw [massT,g.sumOrbit,← Flux.contraction _ _ _ a b c]
    simp only [coeff,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,kernel,dn,eneg,da p r,da q p,da r q,dp,dr]
    ring
  exact z
end XL.Link
end

-- Source module OrbitKey
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 820000
set_option maxRecDepth 3500

abbrev Key := Wave × Wave
abbrev ClassSet := Finset Key
abbrev F4 := force 4
def lastK (a : Key) := -(a.1+a.2)
def cls (a : Key) := orbit a.1 a.2 (lastK a)
def ec (e : Wave) := orbit e (-below e) (-F4)
def band (K : ℕ) := {v : Wave | v.1.natAbs ≤ K ∧ v.2.natAbs ≤ K}
def Box (K : ℕ) := (Finset.Icc (-(K:ℤ)) K) ×ˢ (Finset.Icc (-(K:ℤ)) K)
variable {p q r e d : Wave} {a : Key} {K : ℕ}

theorem memBox {v : Wave} : v ∈ Box K ↔ v ∈ band K := by
  simp only [Box,Finset.mem_product,Finset.mem_Icc,band,mem_ofPred_eq]
  omega

theorem memSelf (a : Key) : a ∈ cls a := by
  simp [cls,orbit]

theorem orbitReverse (p q r : Wave) : orbit (-p) (-q) (-r) = orbit p q r := by
  ext x
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton,neg_neg]
  simp only [or_comm,or_left_comm,or_assoc]

theorem orbitSwap (p q r : Wave) : orbit q p r = orbit p q r := by
  ext x
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton]
  simp only [or_comm,or_left_comm]

theorem orbitRoll (p q r : Wave) : orbit q r p = orbit p q r := by
  ext x
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton]
  simp only [or_comm,or_left_comm,or_assoc]

theorem clsMem (h : p+q+r=0) :
    a ∈ orbit p q r ↔ cls a = orbit p q r := by
  have aux (x y z : Wave) (he : x+y+z=0) : cls (x,y) = orbit x y z := by
    have H : -(x+y)=z := (eq_neg_of_add_eq_zero_left (by rw [add_comm];exact he)).symm
    simp only [cls,lastK,H]
  have rot (x y z : Wave) (he : x+y+z=0) : y+z+x=0 := by rw [← he];abel
  have sw (x y z : Wave) (he : x+y+z=0) : y+x+z=0 := by rw [add_comm y x];exact he
  have six (x y z : Wave) (he : x+y+z=0) :
      cls (x,y) = orbit x y z ∧ cls (x,z) = orbit x y z ∧
      cls (y,x) = orbit x y z ∧ cls (y,z) = orbit x y z ∧
      cls (z,x) = orbit x y z ∧ cls (z,y) = orbit x y z := by
    have hy := rot x y z he
    have hz := rot y z x hy
    exact ⟨aux _ _ _ he,(aux _ _ _ (sw _ _ _ hz)).trans ((orbitSwap z x y).trans
      ((orbitRoll y z x).trans (orbitRoll x y z))),
      (aux _ _ _ (sw _ _ _ he)).trans (orbitSwap x y z),
      (aux _ _ _ hy).trans (orbitRoll x y z),
      (aux _ _ _ hz).trans ((orbitRoll y z x).trans (orbitRoll x y z)),
      (aux _ _ _ (sw _ _ _ hy)).trans ((orbitSwap y z x).trans (orbitRoll x y z))⟩
  constructor
  · intro hm
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := six p q r h
    have hn : -p + -q + -r = 0 := by rw [← neg_add,← neg_add,h,neg_zero]
    have hh := six _ _ _ hn
    rw [orbitReverse] at hh
    obtain ⟨b1,b2,b3,b4,b5,b6⟩ := hh
    simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
  · intro he;rw [← he];exact memSelf _

theorem edgeClose (e : Wave) : e + -below e + -F4 = 0 := by
  ext <;> simp [below,F4,force]
theorem edgeTri (he : 0 < e.1) : Triangle e (-below e) (-F4) := by
  refine ⟨edgeClose e,?_⟩
  have z : det e (-below e) = -4*e.1 := by simp [det,below];ring
  rw [z]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast he.ne')
theorem edgeInj (he : 0 < e.1) (hd : 0 < d.1) (eq : ec e = ec d) : e=d := by
  have h : (e,-below e) ∈ ec d := by rw [← eq];simp [ec,orbit]
  simp only [ec,orbit,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
    below,F4,force,Prod.fst_neg,Prod.snd_neg] at h
  ext <;> omega

theorem inEdge (h : e ∈ edges K) : Anchor.valid e ∧ e ∈ band K ∧ below e ∈ band K := by
  simp only [edges,Finset.mem_product,Finset.mem_Icc,Finset.mem_erase] at h
  simp only [Anchor.valid,band,mem_ofPred_eq,below]
  omega
theorem massEdge (h : Anchor.valid e) : massT e (-below e) (-F4) = fluxEdge e := by
  rw [(edgeTri h.1).mass,edgeFormula h,eneg,eneg,ef];norm_num
end XL.Link
end

-- Source module Paint
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

def site (e d p : Wave) := p=F4 ∨ p=-F4 ∨ uses e d p ∨ uses e d (-p)
def paint (e d : Wave) (u : NS.Field) : NS.Field := fun p =>
  if p = F4 then Complex.I else if p = -F4 then -Complex.I else
  if uses e d p then u p else if uses e d (-p) then conj (u (-p)) else 0

theorem posSite (he : Anchor.valid e) (hd : Anchor.valid d) (hp : uses e d p) : 0 < p.1 := by
  rcases hp with (rfl|rfl)|(rfl|rfl)
  all_goals first | exact he.1 | exact hd.1
theorem outSite (u : NS.Field) (h : ¬site e d p) : paint e d u p = 0 := by
  simp only [site,not_or] at h
  simp [paint,h]
theorem paintForce (e d : Wave) (u : NS.Field) :
    paint e d u F4 = Complex.I ∧ paint e d u (-F4) = -Complex.I := by
  have hn : -F4 ≠ F4 := by norm_num [F4,force]
  simp [paint,hn]
theorem paintAt (he : Anchor.valid e) (hd : Anchor.valid d) (u : NS.Field) (hp : uses e d p) :
    paint e d u p = u p ∧ paint e d u (-p) = conj (u p) := by
  have h := posSite he hd hp
  have a : p ≠ F4 := fun hn => by rw [hn] at h;exact lt_irrefl _ h
  have b : p ≠ -F4 := fun hn => by rw [hn] at h;exact lt_irrefl _ h
  have c : ¬uses e d (-p) := fun hn => by
    have := posSite he hd hn; simp only [Prod.fst_neg] at this;omega
  simp [paint,hp,c,a,b,neg_eq_iff_eq_neg]
theorem paintReal (he : Anchor.valid e) (hd : Anchor.valid d) (u : NS.Field) : RealField (paint e d u) := by
  intro p
  by_cases hp : site e d p
  · rcases hp with h|h|h|h
    · rw [h,(paintForce e d u).1,(paintForce e d u).2,Complex.conj_I]
    · rw [h,neg_neg,(paintForce e d u).1,(paintForce e d u).2,map_neg,Complex.conj_I,neg_neg]
    · rw [(paintAt he hd u h).1,(paintAt he hd u h).2]
    · obtain ⟨a,b⟩ := paintAt he hd u h
      rw [neg_neg] at b
      rw [a,b,starRingEnd_self_apply]
  · have hn : ¬site e d (-p) := by
      simp only [site,neg_neg,neg_eq_iff_eq_neg] at hp ⊢
      tauto
    rw [outSite _ hp,outSite _ hn,map_zero]

theorem paintNorm (he : Anchor.valid e) (hd : Anchor.valid d) (hu : ∀ p, ‖u p‖=1) (p : Wave) :
    ‖paint e d u p‖ = if site e d p then 1 else 0 := by
  split_ifs with h
  · rcases h with h|h|h|h
    · rw [h,(paintForce e d u).1,Complex.norm_I]
    · rw [h,(paintForce e d u).2,norm_neg,Complex.norm_I]
    · rw [(paintAt he hd u h).1,hu]
    · have a := (paintAt he hd u h).2
      rw [neg_neg] at a
      rw [a,Complex.norm_conj,hu]
  · rw [outSite _ h,norm_zero]

theorem negBand (hp : p ∈ band K) : -p ∈ band K := by
  simp only [band,mem_ofPred_eq,Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg] at *
  exact hp
theorem paintSupport (hk : 4 ≤ K) (he : e ∈ edges K) (hd : d ∈ edges K) (u : NS.Field) :
    Supported (band K) (paint e d u) := by
  have a : F4 ∈ band K := by simpa [band,F4,force] using hk
  have b (v) (hv : uses e d v) : v ∈ band K := by
    rcases hv with (rfl|rfl)|(rfl|rfl)
    all_goals first | exact (inEdge he).2.1 | exact (inEdge he).2.2 | exact (inEdge hd).2.1 | exact (inEdge hd).2.2
  intro p hp
  apply outSite
  rintro (h|h|h|h)
  · exact hp (h.symm ▸ a)
  · exact hp (h.symm ▸ negBand a)
  · exact hp (b _ h)
  · exact hp (by simpa using negBand (b _ h))

theorem paintData (hk : 4 ≤ K) (he : e ∈ edges K) (hd : d ∈ edges K) (m : ℕ)
    (V : ℝ → NS.Field) (cont : ∀ p, Continuous (fun t => V t p)) (unit : ∀ t p, ‖V t p‖=1) :
    ∃ a : ℝ, Data m a (fun t => paint e d (V t)) := by
  have x := (inEdge he).1
  have y := (inEdge hd).1
  let b := ∑ k ∈ Box K, W m k ^2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨√b,Real.sqrt_nonneg _,fun t => paintReal x y _,?_,?_,?_⟩
  · intro t
    apply outSite
    have hn : ¬uses e d 0 := fun h => lt_irrefl _ (posSite x y h)
    norm_num [site,hn,F4,force,Prod.ext_iff]
  · intro p
    unfold paint
    by_cases h : p = F4
    · simp_rw [ite_eq_left h];exact continuous_const
    simp_rw [ite_eq_right h]
    by_cases a : p = -F4
    · simp_rw [ite_eq_left a];exact continuous_const
    simp_rw [ite_eq_right a]
    by_cases l : uses e d p
    · simp_rw [ite_eq_left l];exact cont p
    simp_rw [ite_eq_right l]
    by_cases g : uses e d (-p)
    · simp_rw [ite_eq_left g];fun_prop
    simp_rw [ite_eq_right g];exact continuous_const
  · intro t
    refine ⟨Real.sqrt_nonneg _,fun k => mul_nonneg (norm_nonneg _) (wp m k).le,fun s => ?_⟩
    rw [Real.sq_sqrt hb]
    have le : ∑ k ∈ s, (‖paint e d (V t) k‖ * W m k)^2 ≤
        ∑ k ∈ s.filter (· ∈ Box K), W m k ^2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro k _
      split_ifs with h
      · rw [paintNorm x y (unit t)]
        split <;> simp [sq_nonneg]
      · simp [paintSupport hk he hd _ k (mt memBox.mpr h)]
    exact le.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => sq_nonneg _))
end XL.Link
end

-- Source module FieldDelta
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

def ratio (u : NS.Field) (e : Wave) := u e * conj (u (below e))
def pairE (e : Wave) : Finset Wave := {e,-below e}

theorem edis (he : Anchor.valid e) (hd : Anchor.valid d) (ne : e ≠ d) :
    Disjoint (ec e) (ec d) := by
  refine Finset.disjoint_left.mpr fun a hx hy => ne (edgeInj he.1 hd.1 ?_)
  exact ((clsMem (edgeClose e)).mp hx).symm.trans ((clsMem (edgeClose d)).mp hy)
theorem pdis (he : Anchor.valid e) (hd : Anchor.valid d) (ne : e ≠ d) :
    Disjoint (pairE e) (pairE d) := by
  simp only [Finset.disjoint_left,pairE,Finset.mem_insert,Finset.mem_singleton,
    ne_eq,Prod.ext_iff,below,Prod.fst_neg,Prod.snd_neg,Anchor.valid] at *
  intro p
  omega

theorem totalR (he : Anchor.valid e) (ru : RealField u) (hf : u F4 = Complex.I) :
    ∑ a ∈ ec e, NS.tri energy u u u a = fluxEdge e * (ratio u e).im := by
  have H := edgeTri he.1
  rw [← massEdge he,massT,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  change coeff a * prod u a = _
  rw [H.same ru ha,ru (below e),ru F4,hf]
  simp [ratio,Complex.mul_re]
theorem deltaR (he : Anchor.valid e) (hd : Anchor.valid d) (ne : e ≠ d)
    (ru : RealField u) (rw' : RealField w) (uf : u F4 = Complex.I) (wf : w F4 = Complex.I)
    (du : decay u) (dw : decay w)
    (eq : ∀ a : Key, a ∉ ec e → a ∉ ec d → det a.1 a.2 ≠ 0 → prod u a = prod w a) :
    rawT u - rawT w = fluxEdge e*((ratio u e).im - (ratio w e).im) +
      fluxEdge d*((ratio u d).im - (ratio w d).im) := by
  let f := NS.tri energy u u u
  let g := NS.tri energy w w w
  have hu : Summable f := triSum NS.ge du du du
  have hw : Summable g := triSum NS.ge dw dw dw
  change (∑' a, f a) - ∑' a, g a = _
  rw [← hu.tsum_sub hw,tsum_eq_sum (s:=ec e ∪ ec d) _,Finset.sum_union (edis he hd ne),
    Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  · unfold f g
    rw [totalR he ru uf,totalR he rw' wf,totalR hd ru uf,totalR hd rw' wf];ring
  · intro a ha
    rw [Finset.mem_union,not_or] at ha
    change coeff a * prod u a - coeff a * prod w a = 0
    by_cases hn : det a.1 a.2 = 0
    · simp [coeff,kernel,hn]
    · rw [eq a ha.1 ha.2 hn,sub_self]

theorem totalI (he : Anchor.valid e) (ru : RealField u) :
    (∑ p ∈ pairE e, term u F4 p).re = injEdge e * (ratio u e).re := by
  have hn : e ≠ -below e := by
    simp only [ne_eq,Anchor.valid,Prod.ext_iff,below,Prod.fst_neg,Prod.snd_neg] at *;omega
  have sub : F4-e = -below e := by ext <;> simp [F4,force,below]
  have plus : F4 - -below e = e := by ext <;> simp [F4,force,below]
  have fl : det (-below e) e = -det e (-below e) := by simp [det];ring
  rw [pairE,Finset.sum_insert (by simpa using hn),Finset.sum_singleton]
  simp only [term,sub,plus,ru (below e),mul_comm (conj (u (below e))) (u e),
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,injEdge,kernel,fl,eneg,ratio]
  ring

theorem deltaI (he : Anchor.valid e) (hd : Anchor.valid d) (ne : e ≠ d)
    (ru : RealField u) (rw' : RealField w) (du : decay u) (dw : decay w)
    (eq : ∀ p : Wave, p ∉ pairE e → p ∉ pairE d → u p*u (F4-p)=w p*w (F4-p)) :
    (adv u F4).re - (adv w F4).re = injEdge e*((ratio u e).re - (ratio w e).re) +
      injEdge d*((ratio u d).re - (ratio w d).re) := by
  rw [← Complex.sub_re,adv,adv,← (termSum du F4).tsum_sub (termSum dw F4),
    tsum_eq_sum (s:=pairE e ∪ pairE d) _,Finset.sum_union (pdis he hd ne),
    Finset.sum_sub_distrib,Finset.sum_sub_distrib,Complex.add_re,Complex.sub_re,Complex.sub_re,
    totalI he ru,totalI he rw',totalI hd ru,totalI hd rw']
  · ring
  · intro p hp
    rw [Finset.mem_union,not_or] at hp
    simp only [term,eq p hp.1 hp.2,sub_self]
end XL.Link
end

-- Source module Shape
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

theorem thirdF (h : p+q=F4) : q = -below p := by
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,below,F4,force,Prod.fst_neg,Prod.snd_neg] at *
  omega

theorem orientForce {P : Wave → Prop} (sym : ∀ a, P a → P (-a))
    (h : p+q+r=0) (hp : P p) (hq : P q) (hr : P r)
    (nf : ¬ Off p q r) (nz : p.1 ≠ 0 ∨ q.1 ≠ 0 ∨ r.1 ≠ 0) :
    ∃ a : Wave, 0 < a.1 ∧ P a ∧ P (below a) ∧ orbit p q r = ec a := by
  have two (x y : Wave) (hx : P x) (hy : P y) (sum : x+y=F4)
      (hn : x.1 ≠ 0 ∨ y.1 ≠ 0) (hm : (x,y) ∈ orbit p q r) :
      ∃ a : Wave, 0 < a.1 ∧ P a ∧ P (below a) ∧ orbit p q r = ec a := by
    have H := ((clsMem h).mp hm).symm
    have hxy : x+y + -F4=0 := by rw [sum,add_neg_cancel]
    rw [(clsMem hxy).mp (by simp [orbit] : (x,y) ∈ orbit x y (-F4))] at H
    by_cases px : 0 < x.1
    · have eq := thirdF sum
      rw [eq] at hy H
      exact ⟨x,px,hx,by simpa using sym _ hy,H⟩
    · have py : 0 < y.1 := by
        have l := congrArg Prod.fst sum
        simp only [Prod.fst_add,F4,force] at l;omega
      have eq := thirdF (show y+x=F4 by rw [add_comm,sum])
      rw [← orbitSwap x y (-F4),eq] at H
      rw [eq] at hx
      exact ⟨y,py,hy,by simpa using sym _ hx,H⟩
  unfold Off at nf
  push Not at nf
  obtain ⟨k,hk,hf⟩ := nf
  rw [hf] at hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with a|a|a|a|a|a
  · apply two (-q) (-r) (sym _ hq) (sym _ hr)
    case hm => simp [orbit]
    all_goals simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,F4,force] at a h ⊢
    all_goals omega
  · apply two (-p) (-r) (sym _ hp) (sym _ hr)
    case hm => simp [orbit]
    all_goals simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,F4,force] at a h ⊢
    all_goals omega
  · apply two (-p) (-q) (sym _ hp) (sym _ hq)
    case hm => simp [orbit]
    all_goals simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,F4,force] at a h ⊢
    all_goals omega
  · apply two q r hq hr
    case hm => simp [orbit]
    all_goals simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,F4,force] at a h ⊢
    all_goals omega
  · apply two p r hp hr
    case hm => simp [orbit]
    all_goals simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,F4,force] at a h ⊢
    all_goals omega
  · apply two p q hp hq
    case hm => simp [orbit]
    all_goals simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,F4,force] at a h ⊢
    all_goals omega





theorem signSite (e d : Wave) (p : Wave) (hp : site e d p) : site e d (-p) := by
  simp only [site,neg_neg,neg_eq_iff_eq_neg] at hp ⊢;tauto

theorem positiveUse (he : Anchor.valid e) (hd : Anchor.valid d) (hp : site e d p) (h : 0 < p.1) :
    uses e d p := by
  rcases hp with a|a|a|a
  · rw [a] at h; exact False.elim (lt_irrefl _ h)
  · rw [a] at h; exact False.elim (lt_irrefl _ h)
  · exact a
  · have := posSite he hd a; simp only [Prod.fst_neg] at this;omega

theorem closedSite (he : Anchor.valid e) (hd : Anchor.valid d)
    (h : p+q+r=0) (hp : site e d p) (hq : site e d q) (hr : site e d r)
    (mode : separated e d ∨ (clean e d ∧ det p q ≠ 0)) :
    ∃ a : Wave, 0 < a.1 ∧ uses e d a ∧ uses e d (below a) ∧ orbit p q r = ec a := by
  have nz : p.1 ≠ 0 ∨ q.1 ≠ 0 ∨ r.1 ≠ 0 := by
    by_contra! n
    have vert (v : Wave) (hv : site e d v) (hv0 : v.1=0) : v.2=4 ∨ v.2=-4 := by
      rcases hv with a|a|a|a
      · rw [a];exact Or.inl rfl
      · rw [a];exact Or.inr rfl
      · have := posSite he hd a;omega
      · have := posSite he hd a;simp only [Prod.fst_neg] at this;omega
    have zz := congrArg Prod.snd h
    simp only [Prod.snd_add,Prod.snd_zero] at zz
    have := vert p hp n.1
    have := vert q hq n.2.1
    have := vert r hr n.2.2
    omega
  by_cases off : Off p q r
  · have sign (v : Wave) (hv : site e d v) (hv' : v ∈ six p q r) (hn : -v ∈ six p q r) :
        uses e d v ∨ uses e d (-v) := by
      rcases hv with a|a|a
      · exact False.elim (off _ hv' a)
      · exact False.elim (off _ hn (by rw [a,neg_neg]))
      · exact a
    have ban (x y z : Wave) (hx : uses e d x) (hy : uses e d y) (hz : uses e d z)
        (eq : x+y=z) : x=y := by
      by_contra ne
      rcases mode with a|a
      · exact noCollision he hd a hx hy hz eq
      · exact a.1 x y z hx hy hz ne eq
    have distn : p ≠ q ∧ p ≠ r ∧ q ≠ r ∨ separated e d := by
      rcases mode with a|a
      · exact Or.inr a
      · have g : Triangle p q r := ⟨h,a.2⟩
        obtain ⟨a,b,_,_,_,_,c,_⟩ := g.distinct
        exact Or.inl ⟨a,b,c⟩
    have no (x y z : Wave) (hx : uses e d x) (hy : uses e d y) (hz : uses e d z)
        (diff : x ≠ y ∨ separated e d) (eq : x+y=z) : False := by
      rcases diff with A|A
      · exact A (ban _ _ _ hx hy hz eq)
      · exact noCollision he hd A hx hy hz eq
    exfalso
    rcases sign p hp (by simp [six]) (by simp [six]) with a|a <;>
      rcases sign q hq (by simp [six]) (by simp [six]) with b|b <;>
      rcases sign r hr (by simp [six]) (by simp [six]) with c|c
    all_goals have A := posSite he hd a; have B := posSite he hd b; have C := posSite he hd c
    all_goals simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,
      Prod.fst_zero,Prod.snd_zero] at A B C h
    · omega
    · apply no _ _ _ a b c
      all_goals simp only [separated,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at distn ⊢
      all_goals omega
    · apply no _ _ _ a c b
      all_goals simp only [separated,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at distn ⊢
      all_goals omega
    · apply no _ _ _ b c a
      all_goals simp only [separated,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at distn ⊢
      all_goals omega
    · apply no _ _ _ b c a
      all_goals simp only [separated,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at distn ⊢
      all_goals omega
    · apply no _ _ _ a c b
      all_goals simp only [separated,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at distn ⊢
      all_goals omega
    · apply no _ _ _ a b c
      all_goals simp only [separated,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at distn ⊢
      all_goals omega
    · omega


  obtain ⟨a,pa,sa,sb,eq⟩ := orientForce (signSite e d) h hp hq hr off nz
  exact ⟨a,pa,positiveUse he hd sa pa,positiveUse he hd sb pa,eq⟩
end XL.Link
end

-- Source module Localize
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

def stable (e d : Wave) (u w : NS.Field) :=
  ∀ v, v ≠ e → v ≠ d → ratio u v = ratio w v

theorem ratioPaint (he : Anchor.valid e) (hd : Anchor.valid d) (u : NS.Field)
    (hx : uses e d v) (hy : uses e d (below v)) :
    ratio (paint e d u) v = ratio u v := by
  rw [ratio,(paintAt he hd u hx).1,(paintAt he hd u hy).1];rfl

theorem ratioED (he : Anchor.valid e) (hd : Anchor.valid d) (u : NS.Field) :
    ratio (paint e d u) e = ratio u e ∧ ratio (paint e d u) d = ratio u d :=
  ⟨ratioPaint he hd u (.inl (.inl rfl)) (.inl (.inr rfl)),
   ratioPaint he hd u (.inr (.inl rfl)) (.inr (.inr rfl))⟩

theorem preserveAdv (he : Anchor.valid e) (hd : Anchor.valid d) (st : stable e d u w)
    (p : Wave) (pe : p ∉ pairE e) (pd : p ∉ pairE d) :
    paint e d u p * paint e d u (F4-p) = paint e d w p * paint e d w (F4-p) := by
  let q := F4-p
  have pq : p+q=F4 := by unfold q;abel
  change paint e d u p * paint e d u q = paint e d w p * paint e d w q
  by_cases hp : site e d p
  · by_cases hq : site e d q
    · have good (x y : Wave) (sx : site e d x) (sy : site e d y)
          (sum : x+y=F4) (hx : 0 < x.1) (xe : x ≠ e) (xd : x ≠ d) :
          paint e d u x * paint e d u y = paint e d w x * paint e d w y := by
        have a := positiveUse he hd sx hx
        have b : uses e d (below x) := by
          have s := signSite _ _ _ sy
          rw [thirdF sum,neg_neg] at s
          exact positiveUse he hd s hx
        rw [thirdF sum,(paintAt he hd u a).1,(paintAt he hd w a).1,
          (paintAt he hd u b).2,(paintAt he hd w b).2]
        exact st x xe xd
      simp only [pairE,Finset.mem_insert,Finset.mem_singleton,not_or] at pe pd
      by_cases a : 0 < p.1
      · exact good p q hp hq pq a pe.1 pd.1
      have qp : q+p=F4 := by rw [add_comm];exact pq
      by_cases b : 0 < q.1
      · rw [mul_comm,mul_comm (paint e d w p)]
        exact good q p hq hp qp b (fun t => pe.2 (by rw [thirdF qp,t]))
          (fun t => pd.2 (by rw [thirdF qp,t]))
      have vert (v : Wave) (s : site e d v) (h : v.1=0) : v.2=4 ∨ v.2=-4 := by
        rcases s with rfl|rfl|s|s
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have := posSite he hd s;omega
        · have := posSite he hd s;simp only [Prod.fst_neg] at this;omega
      simp only [F4,force,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at pq
      have X := vert p hp (by omega)
      have Y := vert q hq (by omega)
      omega
    · rw [outSite _ hq,outSite _ hq,mul_zero,mul_zero]
  · rw [outSite _ hp,outSite _ hp,zero_mul,zero_mul]

theorem preserveProd (he : Anchor.valid e) (hd : Anchor.valid d) (st : stable e d u w)
    (a : Key) (ae : a ∉ ec e) (ad : a ∉ ec d)
    (mode : separated e d ∨ (clean e d ∧ det a.1 a.2 ≠ 0)) :
    prod (paint e d u) a = prod (paint e d w) a := by
  by_cases hp : site e d a.1
  · by_cases hq : site e d a.2
    · by_cases hr : site e d (-(a.1+a.2))
      · obtain ⟨v,pv,x,y,eq⟩ := closedSite he hd (add_neg_cancel _) hp hq hr mode
        have ha : a ∈ ec v := eq ▸ (show a ∈ orbit a.1 a.2 (-(a.1+a.2)) from memSelf _)
        have ne : v ≠ e := fun t => ae (t ▸ ha)
        have nd : v ≠ d := fun t => ad (t ▸ ha)
        have lemma1 (z : NS.Field) : prod (paint e d z) a = (ratio z v * -Complex.I).re := by
          rw [(edgeTri pv).same (paintReal he hd z) ha,(paintAt he hd z x).1,
              (paintAt he hd z y).2,(paintForce e d z).2];rfl
        rw [lemma1,lemma1,st v ne nd]
      · simp only [prod,outSite _ hr,mul_zero]
    · simp only [prod,outSite _ hq,mul_zero,zero_mul]
  · simp only [prod,outSite _ hp,zero_mul]

theorem paintedDecay (he : e ∈ edges K) (hd : d ∈ edges K) (hk : 4 ≤ K)
    (hu : ∀ p, ‖u p‖ = 1) : decay (paint e d u) := by
  obtain ⟨a,D⟩ := paintData hk he hd 12 (fun _ => u) (fun _ => continuous_const) (fun _ => hu)
  have bound : Bound a (paint e d u) := fun k =>
    (mul_le_mul_of_nonneg_left (wle (m:=12) (j:=3) (by decide) k) (norm_nonneg _)).trans
      ((D.sob 0).le k)
  exact bound.dec
end XL.Link
end

-- Source module Realize
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}


def phaseLaw (e d : Wave) (u : NS.Field) (t : ℝ) :=
  (∀ p, ‖u p‖=1) ∧ ratio u e = enc (root t) t ∧
  ratio u d = enc (other (injEdge e) (injEdge d) t) (root (other (injEdge e) (injEdge d) t)) ∧
  (∀ v, v ≠ e → v ≠ d → ratio u v = 1) ∧
  injEdge e*(ratio u e).re + injEdge d*(ratio u d).re = injEdge e

theorem boundedLift (ne : e ≠ d) (hd : Anchor.valid d) :
    ∃ V : ℝ → NS.Field, (∀ v, Continuous (fun t => V t v)) ∧ (∀ t v, ‖V t v‖=1) ∧
      ∀ᶠ t : ℝ in 𝓝 0, phaseLaw e d (V t) t := by
  obtain ⟨W,c,H⟩ := liftRatios e d ne (injEdge e) (injEdge d) (edgeWeights hd).1
  have E : ∀ᶠ t : ℝ in 𝓝 0, phaseLaw e d (W t) t := H
  obtain ⟨r,hr,incl⟩ := Metric.mem_nhds_iff.mp E
  let g (t : ℝ) := max (-(r/2)) (min t (r/2))
  have C : Continuous g := by unfold g;fun_prop
  have G (t : ℝ) : phaseLaw e d (W (g t)) (g t) := by
    apply incl
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    unfold g
    exact ⟨lt_max_of_lt_left (by linarith),max_lt (by linarith) (min_lt_of_right_lt (by linarith))⟩
  refine ⟨fun t => W (g t),fun v => (c v).comp C,fun t => (G t).1,?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : -(r/2)<0) (by linarith : 0<r/2)] with t ht
  have eq : g t = t := by unfold g;rw [min_eq_left ht.2.le,max_eq_right ht.1.le]
  have out := G t
  rw [eq] at out
  simpa only [eq] using out

theorem sparseRealization (m : ℕ) (hk : 4 ≤ K) (he : e ∈ edges K) (hd : d ∈ edges K)
    (ne : e ≠ d) (J : Set Key)
    (me : ∀ a ∈ J, a ∉ ec e) (md : ∀ a ∈ J, a ∉ ec d)
    (mode : separated e d ∨ (clean e d ∧ ∀ a ∈ J, det a.1 a.2 ≠ 0)) :
    ∃ (f : ℝ → NS.Field) (a E : ℝ), Data m a f ∧
      (∀ y, Supported (band K) (f y)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, Match J (f t) (f 0) ∧
        rawT (f t) = E + response (injEdge e) (injEdge d) (fluxEdge e) (fluxEdge d) t := by
  have A := (inEdge he).1
  have B := (inEdge hd).1
  obtain ⟨V,c,unit,h⟩ := boundedLift ne B
  obtain ⟨a,D⟩ := paintData hk he hd m V c unit
  let f := fun t => paint e d (V t)
  let R := response (injEdge e) (injEdge d) (fluxEdge e) (fluxEdge d)
  refine ⟨f,a,rawT (f 0)-R 0,D,fun _ => paintSupport hk he hd _,?_⟩
  have y0 := h.self_of_nhds
  have real (t) : RealField (f t) := paintReal A B _
  have decayF (t) : decay (f t) := paintedDecay he hd hk (unit t)
  have forc (t) : f t F4 = Complex.I := (paintForce _ _ _).1
  have e0 (t) : ratio (f t) e = ratio (V t) e := (ratioED A B _).1
  have d0 (t) : ratio (f t) d = ratio (V t) d := (ratioED A B _).2
  filter_upwards [h] with t yt
  have st : stable e d (V t) (V 0) := fun v ve vd =>
    (yt.2.2.2.1 v ve vd).trans (y0.2.2.2.1 v ve vd).symm
  have law (s) (z : phaseLaw e d (V s) s) :
      fluxEdge e * (ratio (f s) e).im + fluxEdge d * (ratio (f s) d).im = R s := by
    rw [e0,d0,z.2.1,z.2.2.1];rfl
  refine ⟨⟨fun k => (paintNorm A B (unit t) k).trans (paintNorm A B (unit 0) k).symm,
    by rw [forc,forc],?_,?_⟩,?_⟩
  · have eq := deltaI A B ne (real t) (real 0) (decayF t) (decayF 0) (preserveAdv A B st)
    rw [e0,e0,d0,d0] at eq
    change (adv (f t) F4).re = (adv (f 0) F4).re
    linarith [yt.2.2.2.2,y0.2.2.2.2]
  · intro j hj
    exact preserveProd A B st j (me j hj) (md j hj)
      (mode.imp_right fun H => ⟨H.1,H.2 j hj⟩)
  · have eq := deltaR A B ne (real t) (real 0) (forc t) (forc 0) (decayF t) (decayF 0)
      (fun j je jd det0 => preserveProd A B st j je jd (mode.imp_right fun H => ⟨H.1,det0⟩))
    change rawT (f t) = rawT (f 0) - R 0 + R t
    linarith [law t yt,law 0 y0]
end XL.Link
end

-- Source module Classes
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

def activeKeys (K : ℕ) :=
  ((Box K) ×ˢ (Box K)).filter fun a => lastK a ∈ band K ∧ Active a.1 a.2 (lastK a)
def classes (K : ℕ) := (activeKeys K).image cls
def forcedClasses (K : ℕ) := (edges K).image ec
def away (K : ℕ) := classes K \ forcedClasses K
def bought (K : ℕ) (J : Finset Key) := (edges K).filter (fun v => ec v ∈ J.image cls)
def rest (K : ℕ) (J : Finset Key) := J.image cls \ (away K ∪ (bought K J).image ec)

theorem memClass {s : ClassSet} : s ∈ classes K ↔
    ∃ p ∈ band K, ∃ q ∈ band K, ∃ r ∈ band K, Active p q r ∧ orbit p q r = s := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
    simp only [activeKeys,Finset.mem_filter,Finset.mem_product,memBox] at ha
    exact ⟨_,ha.1.1,_,ha.1.2,_,ha.2.1,ha.2.2,eq⟩
  · rintro ⟨p,hp,q,hq,r,hr,g,rfl⟩
    refine Finset.mem_image.mpr ⟨(p,q),?_,(clsMem g.closed).mp (by simp [orbit])⟩
    unfold activeKeys
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨memBox.mpr hp,memBox.mpr hq⟩,?_⟩
    change -(p+q) ∈ band K ∧ Active p q (-(p+q))
    rw [g.sums.1]
    exact ⟨hr,g⟩

theorem triDet (g : Triangle p q r) {a : Key} (ha : a ∈ orbit p q r) :
    det a.1 a.2 ≠ 0 := by
  have hr : r = -(p+q) := g.sums.1.symm
  have dn (x y : Wave) : det (-x) (-y) = det x y := by simp [det]
  have da (x y : Wave) : det x y = -det y x := by simp [det];ring
  have dp : det q r = det p q := by rw [hr];simp [det];ring
  have dr : det r p = det p q := by rw [hr];simp [det];ring
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [dn,da p r,da q p,da r q,dp,dr,neg_ne_zero];exact g.nz

theorem forcedActive (g : Active p q r) (hp : p ∈ band K) (hq : q ∈ band K)
    (hr : r ∈ band K) (hf : ¬ Off p q r) :
    orbit p q r ∈ (edges K \ anchors).image ec := by
  have nz : p.1 ≠ 0 ∨ q.1 ≠ 0 ∨ r.1 ≠ 0 := by
    by_contra! h
    exact g.nz (by simp [det,h])
  obtain ⟨v,hv,va,vb,eq⟩ := orientForce (P:=fun k => k ∈ band K)
    (fun _ => negBand) g.closed hp hq hr hf nz
  have mass : massT v (-below v) (-F4) ≠ 0 := by
    have H := g.nonzero
    unfold massT at *
    unfold ec at eq
    rw [eq] at H
    exact H
  have nv : v.2 ≠ 2 := by
    intro hy
    have eqw : energy v = energy (-below v) := by
      rw [eneg];norm_num [energy,below,hy]
    apply mass
    rw [(edgeTri hv).mass,Flux.alternating,eqw,sub_self];ring
  have ok : Anchor.valid v := ⟨hv,nv⟩
  have na : v ∉ anchors := fun ha => mass ((massEdge ok).trans
    ((edgeWeights ok).2.mpr (member.mp ha)))
  refine Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨?_,na⟩,eq.symm⟩
  simp only [band,mem_ofPred_eq,below] at va vb
  simp only [edges,Finset.mem_product,Finset.mem_Icc,Finset.mem_erase];omega

theorem awayOff (g : Active p q r) (hp : p ∈ band K) (hq : q ∈ band K)
    (hr : r ∈ band K) (ha : orbit p q r ∈ away K) : Off p q r := by
  by_contra hf
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (forcedActive g hp hq hr hf)
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨v,(Finset.mem_sdiff.mp hv).1,eq⟩)

theorem classCap (K : ℕ) :
    (classes K).card ≤ (away K).card + (edges K \ anchors).card := by
  have sub : classes K ⊆ away K ∪ (edges K \ anchors).image ec := by
    intro s hs
    by_cases h : s ∈ forcedClasses K
    · obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp h
      obtain ⟨p,_,q,_,r,_,g,hs'⟩ := memClass.mp hs
      have m := g.nonzero
      unfold massT at m
      rw [hs',← eq] at m
      have na : v ∉ anchors := by
        intro a
        have ok := (inEdge hv).1
        exact m ((massEdge ok).trans ((edgeWeights ok).2.mpr (member.mp a)))
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,na⟩,eq⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hs,h⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

theorem countPaid (J : Finset Key) (ha : away K ⊆ J.image cls) :
    (away K).card + (bought K J).card + (rest K J).card ≤ J.card := by
  have h : away K ∪ (bought K J).image ec ⊆ J.image cls := by
    intro s hs
    rcases Finset.mem_union.mp hs with x|x
    · exact ha x
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp x
    exact (Finset.mem_filter.mp hv).2
  have dis : Disjoint (away K) ((bought K J).image ec) := by
    refine Finset.disjoint_left.mpr ?_
    intro s hs h'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h'
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,rfl⟩)
  have size : ((bought K J).image ec).card = (bought K J).card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy
    exact edgeInj (inEdge (Finset.mem_filter.mp hx).1).1.1 (inEdge (Finset.mem_filter.mp hy).1).1.1
  have eq := Finset.card_sdiff_add_card_eq_card h
  have le : (J.image cls).card ≤ J.card := Finset.card_image_le
  rw [Finset.card_union_of_disjoint dis,size] at eq
  unfold rest
  omega

theorem noRest {J : Finset Key} (h : (rest K J).card=0) :
    ∀ a ∈ J, det a.1 a.2 ≠ 0 := by
  intro a ha
  have mem : cls a ∈ away K ∪ (bought K J).image ec := by
    by_contra n
    have x : cls a ∈ rest K J := Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem cls ha,n⟩
    rw [Finset.card_eq_zero.mp h] at x
    exact Finset.notMem_empty _ x
  rcases Finset.mem_union.mp mem with x|x
  · obtain ⟨p,_,q,_,r,_,g,eq⟩ := memClass.mp (Finset.mem_sdiff.mp x).1
    exact triDet ⟨g.closed,g.nz⟩ (by rw [eq];exact memSelf _)
  · obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp x
    exact triDet (edgeTri (inEdge (Finset.mem_filter.mp hv).1).1.1)
      (by change a ∈ ec v; rw [eq];exact memSelf _)
end XL.Link
end

-- Source module Contract
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

abbrev Trajectory := ℝ → NS.Field
def Initial (K : ℕ) (u : NS.Field) := RealField u ∧ u 0=0 ∧ Supported (band K) u
def Runs (m : ℕ) (ν T : ℝ) (u : Trajectory) :=
  Bounded m T u ∧ NS.D T u (fun t => rhs univ 4 ν (u t))
def outputEZ (u : Trajectory) (t : ℝ) : Code.Pair :=
  (moment NS.inv (u t),moment unitW (u t))

/-- The sensor list is fixed independently of the center. A book may depend on the center
and time scale. It works on one whole neighborhood and hence all smaller radii. -/
def CostAt (K m : ℕ) (ν : ℝ) (J : Finset Key) (x : NS.Field) (k : ℕ) :=
  ∃ d s : ℝ, 0 < d ∧ 0 < s ∧ ∀ h : ℝ, 0 < h → h ≤ s →
    ∃ book : Fin k → Code.Path, ∀ u : Trajectory, Initial K (u 0) →
      Sob m d (u 0 - x) → Match ↑J (u 0) x → Runs m ν (2*h) u →
      ∃ i, ∀ t ∈ Icc h (2*h), Code.close (outputEZ u t) (book i t) (h^3)

def Works (K m : ℕ) (ν : ℝ) (J : Finset Key) :=
  ∀ x : NS.Field, Initial K x → ∃ k : ℕ, CostAt K m ν J x k
def Single (K m : ℕ) (ν : ℝ) (J : Finset Key) :=
  ∀ x : NS.Field, Initial K x → CostAt K m ν J x 1

variable {ν T R : ℝ} {J : Finset Key} {B : Type} [MetricSpace B]
theorem Runs.cut {u : Trajectory} {t : ℝ} (h : Runs m ν T u) (le : t ≤ T) : Runs m ν t u := by
  obtain ⟨⟨M,bd⟩,ode⟩ := h
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right le
  exact ⟨⟨M,fun x hx => bd x (sub hx)⟩,fun x hx p => (ode x (sub hx) p).mono sub⟩

theorem finiteSob {d : ℝ} (hw : Supported (band K) w) (hd : 0 ≤ d)
    (bound : ∑ k ∈ Box K, (‖w k‖*W m k)^2 ≤ d^2) : Sob m d w := by
  refine ⟨hd,fun k => mul_nonneg (norm_nonneg _) (wp m k).le,fun s => ?_⟩
  have eq : ∑ k ∈ s.filter (· ∈ Box K), (‖w k‖*W m k)^2 =
      ∑ k ∈ s, (‖w k‖*W m k)^2 := by
    refine Finset.sum_subset (fun _ h => (Finset.mem_filter.mp h).1) ?_
    intro k hk hn
    have H : k ∉ band K := fun h => hn (Finset.mem_filter.mpr ⟨hk,memBox.mpr h⟩)
    simp [hw _ H]
  rw [← eq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ => sq_nonneg _)).trans bound

theorem Initial.sob {x : NS.Field} (H : Initial K x) (m : ℕ) : ∃ a : ℝ, Sob m a x := by
  let s := ∑ k ∈ Box K, (‖x k‖*W m k)^2
  have p : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨√s,finiteSob H.2.2 (Real.sqrt_nonneg _) (Real.sq_sqrt p).symm.le⟩

theorem nearSob {x : B} {f : B → NS.Field} (hf : ∀ p, Continuous (fun t => f t p))
    (sup : ∀ t, Supported (band K) (f t)) {d : ℝ} (hd : 0 < d) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x ≤ r → Sob m d (f y - f x) := by
  let E := fun y => ∑ k ∈ Box K, (‖f y k-f x k‖ * W m k)^2
  have c : Continuous E := by unfold E;fun_prop
  have gt : E x < d^2 := by simpa [E] using pow_pos hd 2
  obtain ⟨r,p,q⟩ := Metric.mem_nhds_iff.mp (c.continuousAt.eventually (gt_mem_nhds gt))
  refine ⟨r/2,by positivity,fun y hy => finiteSob (K:=K) ?_ hd.le ?_⟩
  · intro k hk
    simp [sup y k hk,sup x k hk]
  · have l : E y < d^2 := q (Metric.mem_ball.mpr (hy.trans_lt (by linarith)))
    exact l.le

def neighborhood (f : B → NS.Field) (x : B) (J : Finset Key) (r : ℝ) :=
  {y | Match ↑J (f y) (f x) ∧ dist y x ≤ r}

theorem Works.family (H : Works K m ν J) {f : B → NS.Field} {x : B} {w : Curve B}
    (init : ∀ y, Initial K (f y)) (hf : ∀ p, Continuous (fun t => f t p))
    (i : ∀ y, w y 0 = f y) (F : Flow w univ 4 ν T R x) (hb : HBound m x R T w) :
    ∃ r : ℝ, 0 < r ∧ UniformBooks (neighborhood f x J r) (Target w) := by
  obtain ⟨k,d,s,hd,hs,A⟩ := H _ (init x)
  obtain ⟨r,hr,W⟩ := nearSob (x:=x) hf (fun t => (init t).2.2) hd m
  refine ⟨min r R,lt_min hr F.radius,k,min s (T/2),lt_min hs (half_pos F.time),?_⟩
  intro h hh l
  obtain ⟨book,g⟩ := A h hh (l.trans (min_le_left _ _))
  refine ⟨book,fun y hy => ?_⟩
  have hR := hy.2.trans (min_le_right _ _)
  obtain ⟨M,G⟩ := hb
  have sol : Runs m ν T (w y) := ⟨⟨M,G y hR⟩,F.ode y hR⟩
  apply g (w y)
  · rw [i];exact init y
  · rw [i];exact W y (hy.2.trans (min_le_left _ _))
  · rw [i];exact hy.1
  · exact sol.cut (by linarith [l.trans (min_le_right _ _ : min s (T/2) ≤ T/2)])
end XL.Link
end

-- Source module Lower
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

variable {ν : ℝ} {J : Finset Key}

theorem Works.requiresOrbit (H : Works K m ν J) (hv : 0 < ν) (hm : 12 ≤ m)
    (hp : p ∈ band K) (hq : q ∈ band K) (hr : r ∈ band K) (g : Active p q r) (off : Off p q r) :
    orbit p q r ∈ J.image cls := by
  obtain ⟨T,w,phys⟩ := g.evolve hv hm
  obtain ⟨_,D⟩ := g.data m
  have sup (y) : Initial K (wave p q r y) := by
    refine ⟨D.real y,D.mean y,fun k hk => outside _ _ _ _ _ ?_⟩
    simp only [Finset.mem_coe,six,Finset.mem_insert,Finset.mem_singleton]
    rintro (a|a|a|a|a|a)
    all_goals rw [a] at hk
    all_goals first | exact hk hp | exact hk hq | exact hk hr |
      exact hk (negBand hp) | exact hk (negBand hq) | exact hk (negBand hr)
  obtain ⟨F,b⟩ := phys.2.2 reg
  obtain ⟨d,hd,k,t,ht,B⟩ := H.family sup D.cont (fun z => (phys.2.1 z).1) F b
  have hb : LocalBound p q r ↑J w reg := by
    refine ⟨k,min d t,lt_min hd ht,fun δ h _ l hh hl => ⟨k,le_rfl,?_⟩⟩
    obtain ⟨book,c⟩ := B h hh (hl.trans (min_le_right _ _))
    exact ⟨book,fun z hz => c z ⟨hz.1,hz.2.trans (l.trans (min_le_left _ _))⟩⟩
  obtain ⟨a,ha,ho⟩ := mandatory g off hv hm phys hb
  exact Finset.mem_image.mpr ⟨a,ha,(clsMem g.closed).mp ho⟩

theorem Works.mandates (H : Works K m ν J) (hv : 0 < ν) (hm : 12 ≤ m) :
    away K ⊆ J.image cls := by
  intro s hs
  obtain ⟨p,hp,q,hq,r,hr,g,rfl⟩ := memClass.mp (Finset.mem_sdiff.mp hs).1
  have off := awayOff g hp hq hr hs
  exact H.requiresOrbit hv hm hp hq hr g off

theorem notBought {v : Wave} (miss : v ∈ edges K \ bought K J) :
    ∀ a ∈ J, a ∉ ec v := by
  intro a ha hx
  obtain ⟨h,n⟩ := Finset.mem_sdiff.mp miss
  exact n (Finset.mem_filter.mpr ⟨h,Finset.mem_image.mpr ⟨a,ha,(clsMem (edgeClose v)).mp hx⟩⟩)

theorem Works.forced (H : Works K m ν J) (hv : 0 < ν) (hm : 12 ≤ m) (hk : 4 ≤ K) :
    (edges K \ anchors).card ≤ (bought K J).card + (rest K J).card := by
  refine conditionalThreshold hv hm hk ↑J (bought K J) _ ?_ ?_
  · intro f a T w D sup init F b
    exact H.family (f:=f) (fun y => ⟨D.real y,D.mean y,sup y⟩)
      D.cont (fun y => (init y).1) F b
  · intro e he d hd ne _ mode
    refine sparseRealization m hk (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp hd).1
      ne ↑J (notBought he) (notBought hd) ?_
    exact mode.imp_right (fun x => ⟨x.2,noRest x.1⟩)

theorem lowerThreshold (hv : 0 < ν) (hm : 12 ≤ m) (hk : 4 ≤ K) (H : Works K m ν J) :
    (classes K).card ≤ J.card := by
  have a := H.mandates hv hm
  have b := countPaid J a
  have c := H.forced hv hm hk
  have l := classCap K
  omega
end XL.Link
end

-- Source module Shell
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

variable {ν : ℝ} {J : Finset Key} {x : NS.Field}

structure Shell (K : ℕ) (J : Finset Key) (x : NS.Field) where
  state : NS.Field
  init : Initial K state
  agrees : Match ↑J state x

def onBox (y : Shell K J x) : ↥(Box K) → ℂ := fun p => y.state p.val
theorem onBoxInj : Function.Injective (onBox (K:=K) (J:=J) (x:=x)) := by
  intro y z eq
  have E : y.state = z.state := by
    funext p
    by_cases h : p ∈ band K
    · exact congrFun eq ⟨p,memBox.mpr h⟩
    · rw [y.init.2.2 _ h,z.init.2.2 _ h]
  cases y;cases z;congr
instance shellMetric : MetricSpace (Shell K J x) := MetricSpace.induced onBox onBoxInj inferInstance
def base (J : Finset Key) (h : Initial K x) : Shell K J x := ⟨x,h,reflMatch _ _⟩

theorem shellCont (p : Wave) : Continuous (fun y : Shell K J x => y.state p) := by
  apply Metric.continuous_iff.mpr
  intro y ε he
  refine ⟨ε,he,fun z hz => ?_⟩
  by_cases k : p ∈ band K
  · exact lt_of_le_of_lt (dist_le_pi_dist (onBox z) (onBox y) ⟨p,memBox.mpr k⟩) hz
  · simpa only [y.init.2.2 _ k,z.init.2.2 _ k,dist_self] using he

theorem shellNear (y : Shell K J x) (h : Initial K x) {d : ℝ}
    (b : Sob m d (y.state-x)) : dist y (base J h) ≤ d := by
  change dist (onBox y) (onBox (base J h)) ≤ d
  apply (dist_pi_le_iff b.pos).mpr
  intro p
  rw [dist_eq_norm]
  exact (le_mul_of_one_le_right (norm_nonneg _) (w1 m p.val)).trans (b.le p.val)

theorem shellData (J : Finset Key) (h : Initial K x) (m : ℕ) :
    ∃ a : ℝ, Data m a (fun y : Shell K J x => y.state) := by
  obtain ⟨a,hs⟩ := h.sob m
  refine ⟨a,hs.pos,fun y => y.init.1,fun y => y.init.2.1,shellCont,fun y => ?_⟩
  unfold Sob
  simp only [y.agrees.1]
  exact hs

theorem shellSolve (hv : 0 < ν) (hm : 12 ≤ m) (J : Finset Key) (h : Initial K x) :
    ∃ (T : ℝ) (w : Curve (Shell K J x)),
      Flow w univ 4 ν T 1 (base J h) ∧ HBound m (base J h) 1 T w ∧
      ∀ y, w y 0 = y.state ∧ Strong m (w y) ∧ Runs m ν T (w y) := by
  obtain ⟨_,D⟩ := shellData J h m
  obtain ⟨T,w,ht,c,b,rr,_,z,i,e⟩ := solve (n:=4) (by decide) hv hm D
  exact ⟨T,w,⟨ht,one_pos,fun k => (c k).continuousOn,fun y _ t _ => rr y t,
    fun y _ t _ => z y t,fun _ _ _ _ _ hp => False.elim (hp (mem_univ _)),fun y _ => e y⟩,
    ⟨_,fun y _ t _ s => b.sob y t s⟩,
    fun y => ⟨i y,strong b c y,⟨_,fun t _ => b.sob y t⟩,e y⟩⟩

theorem commonExistence (hv : 0 < ν) (hm : 12 ≤ m) (J : Finset Key) (h : Initial K x) :
    ∃ T : ℝ, 0 < T ∧ ∀ y, Initial K y → Match ↑J y x →
      ∃ u : Trajectory, u 0 = y ∧ Strong m u ∧ Runs m ν T u ∧
        ∀ v, v 0=y → Runs m ν T v → EqOn u v (Icc 0 T) := by
  obtain ⟨T,w,F,_,g⟩ := shellSolve hv hm J h
  refine ⟨T,F.time,fun y i a => ?_⟩
  obtain ⟨y0,s,b⟩ := g ⟨y,i,a⟩
  exact ⟨_,y0,s,b,fun v eq r => PDEFlow.unique (by omega : 6 ≤ m) hv F.time.le b.2 r.2
    b.1 r.1 (y0.trans eq.symm)⟩
end XL.Link
end

-- Source module Upper
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

variable {ν : ℝ} {J : Finset Key} {x : NS.Field}

theorem shellHidden (_hv : 0 < ν) (hm : 12 ≤ m) (hits : Hits (band K) ↑J)
    (h : Initial K x) (y : Shell K J x) : Jet2 ν y.state = Jet2 ν x := by
  obtain ⟨a,D⟩ := shellData J h m
  have B (z : Shell K J x) : Bound a z.state := fun k =>
    (mul_le_mul_of_nonneg_left (wle (m:=m) (j:=3) (by omega) k) (norm_nonneg _)).trans
      ((D.sob z).le k)
  have by' := B y
  have bx : Bound a x := B (base J h)
  have eq := sufficient hits y.agrees y.init.1 h.1 by'.dec bx.dec y.init.2.2
  refine Prod.ext (sameI y.agrees ν) ?_
  have ep := (corrected ν by' y.init.1 y.init.2.1).1
  have ex := (corrected ν bx h.1 h.2.1).1
  rw [ep,ex,eq,sameMom y.agrees.1,y.agrees.2.1]

theorem coversOne (hv : 0 < ν) (hm : 12 ≤ m) (hits : Hits (band K) ↑J) :
    Single K m ν J := by
  intro x h
  obtain ⟨T,w,F,H,w0⟩ := shellSolve hv hm J h
  obtain ⟨M,G⟩ := F.sobolev hm H
  let s := liftFlow univ 4 ν w
  let a := base J h
  let r := fun (_ : Shell K J x) (_ : Fin 3) => (0:ℝ)
  let U := fun (_ : Shell K J x) => Jet2 ν x
  have zero (y) : (s y).w 0 = y.state := (w0 y).1
  have first (y) (hy : dist y a ≤ 1) : NS.hidden 4 (s y) = U y := by
    have e := (G.sol y hy).eqn 0 ⟨le_rfl,F.time.le⟩
    change (s y).v 0 = rhs univ 4 ν ((s y).w 0) at e
    change NS.hidden 4 (s y) = Jet2 ν x
    rw [← shellHidden hv hm hits h y]
    simp only [NS.hidden,Modes.obs,e,zero,Jet2]
  have fixed (y) (_ : dist y a ≤ 1) (_ : r y = r a) :
      report 4 (s y) = report 4 (s a) := by
    have z : (s a).w 0 = x := zero a
    simp only [report,Modes.obs,z,zero,inject,y.agrees.2.1,sameMom y.agrees.1]
  obtain ⟨ρ,hp,E⟩ := expansion G (by decide) first fixed
  refine ⟨ρ,min ρ (T/2),hp,lt_min hp (half_pos F.time),fun t ht hl => ?_⟩
  have window : 2*t ≤ T := by linarith [hl.trans (min_le_right _ _)]
  let b := basePath 4 ν s a
  refine ⟨fun _ => path b (((4:ℤ):ℝ)^2) (2*ν) (Jet2 ν x),fun u init near same runs => ?_⟩
  let y : Shell K J x := ⟨u 0,init,same⟩
  have inF : y ∈ fiber r a ρ := ⟨rfl,shellNear y h near⟩
  have sol := (w0 y).2.2.cut window
  have eq := PDEFlow.unique (by omega : 6 ≤ m) hv (by positivity : 0 ≤ 2*t) runs.2 sol.2
    runs.1 sol.1 (w0 y).1.symm
  refine ⟨0,fun j hj => ?_⟩
  have step := E ρ t le_rfl ht (hl.trans (min_le_left _ _)) y inF j hj
  have idy : outputEZ u j = forecast s y j := by
    have agree := eq (show j ∈ Icc 0 (2*t) from ⟨ht.le.trans hj.1,hj.2⟩)
    unfold outputEZ
    rw [agree];rfl
  rw [idy]
  exact ⟨step.1.trans (by linarith [pow_pos ht 3]),step.2.trans (by linarith [pow_pos ht 3])⟩

theorem representatives (K : ℕ) :
    ∃ J : Finset Key, J.card ≤ (classes K).card ∧ Hits (band K) ↑J ∧
      (∀ a ∈ J, a ∈ activeKeys K) := by
  have chooseK (s : ↥(classes K)) : ∃ a ∈ activeKeys K, cls a = s.val :=
    Finset.mem_image.mp s.property
  choose pick use eq using chooseK
  refine ⟨(classes K).attach.image pick,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro p hp q hq r hr g
    let s : ↥(classes K) := ⟨orbit p q r,memClass.mpr ⟨p,hp,q,hq,r,hr,g,rfl⟩⟩
    exact ⟨pick s,Finset.mem_image_of_mem pick (Finset.mem_attach _ _),(clsMem g.closed).mpr (eq s)⟩
  · intro a ha
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
    exact use s
end XL.Link
end

-- Source module Exact
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

variable {ν : ℝ} {J : Finset Key}

theorem lowerAll (hv : 0 < ν) (hm : 12 ≤ m) (H : Works K m ν J) :
    (classes K).card ≤ J.card := by
  by_cases hk : 4 ≤ K
  · exact lowerThreshold hv hm hk H
  have h : classes K ⊆ J.image cls := by
    intro s hs
    obtain ⟨p,hp,q,hq,r,hr,g,rfl⟩ := memClass.mp hs
    have nf : Off p q r := by
      intro a ha he
      have sub : a ∈ band K := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with h|h|h|h|h|h <;> rw [h]
        all_goals first | exact hp | exact hq | exact hr | exact negBand hp |
          exact negBand hq | exact negBand hr
      rw [he] at sub
      exact hk (by simpa [band,force] using sub)
    exact H.requiresOrbit hv hm hp hq hr g nf
  exact (Finset.card_le_card h).trans Finset.card_image_le

theorem singleWorks (s : Single K m ν J) : Works K m ν J := fun x h => ⟨1,s x h⟩

/-- A nonempty admissible solution family exists for each report before any book is chosen.
The optimum is attained with one message and with actual active keys. -/
theorem exactThreshold (K : ℕ) (hv : 0 < ν) (hm : 12 ≤ m) :
    IsLeast {k : ℕ | ∃ J : Finset Key, J.card=k ∧ Works K m ν J} (classes K).card ∧
    ∃ J : Finset Key, J.card=(classes K).card ∧
      (∀ a ∈ J, a ∈ activeKeys K) ∧ Hits (band K) ↑J ∧ Single K m ν J := by
  obtain ⟨J,le,hits,ok⟩ := representatives K
  have s := coversOne hv hm hits
  have w := singleWorks s
  have eq := le_antisymm le (lowerAll hv hm w)
  refine ⟨⟨⟨J,eq,w⟩,?_⟩,J,eq,ok,hits,s⟩
  rintro k ⟨L,rfl,g⟩
  exact lowerAll hv hm g

theorem boundedIff (K n : ℕ) (hv : 0 < ν) (hm : 12 ≤ m) :
    (∃ J : Finset Key, J.card ≤ n ∧ Works K m ν J) ↔ (classes K).card ≤ n := by
  constructor
  · rintro ⟨J,b,g⟩
    exact (lowerAll hv hm g).trans b
  · intro l
    obtain ⟨J,eq,_,_,s⟩ := (exactThreshold K hv hm).2
    exact ⟨J,eq.le.trans l,singleWorks s⟩
end XL.Link
end

-- Source module Tally
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

theorem classTwelve {s : ClassSet} (h : s ∈ classes K) : s.card = 12 := by
  obtain ⟨p,_,q,_,r,_,g,rfl⟩ := memClass.mp h
  have H := g.sumOrbit (fun _ => (1:ℝ))
  norm_num at H
  exact_mod_cast H

theorem memberActive {s : ClassSet} (hs : s ∈ classes K) {a : Key} (ha : a ∈ s) :
    a ∈ activeKeys K := by
  obtain ⟨p,hp,q,hq,r,hr,g,rfl⟩ := memClass.mp hs
  have det0 := triDet ⟨g.closed,g.nz⟩ ha
  have ok (x y z : Wave) (l : -(x+y)=z) (hx : x ∈ band K) (hy : y ∈ band K)
      (hz : z ∈ band K) (hn : det x y ≠ 0) (ab : energy x ≠ energy y)
      (bc : energy y ≠ energy z) (ac : energy x ≠ energy z) : (x,y) ∈ activeKeys K := by
    unfold activeKeys
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨memBox.mpr hx,memBox.mpr hy⟩,?_⟩
    change -(x+y) ∈ band K ∧ Active x y (-(x+y))
    rw [l]
    exact ⟨hz,by rw [← l];exact ⟨add_neg_cancel _,hn,ab,l.symm ▸ bc,l.symm ▸ ac⟩⟩
  obtain ⟨j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,j10,j11⟩ := g.sums
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok _ _ _ j0 hp hq hr det0
      g.ab g.bc g.ac
  · exact ok _ _ _ j1 hp hr hq det0
      g.ac g.bc.symm g.ab
  · exact ok _ _ _ j2 hq hp hr det0
      g.ab.symm g.ac g.bc
  · exact ok _ _ _ j3 hq hr hp det0
      g.bc g.ac.symm g.ab.symm
  · exact ok _ _ _ j4 hr hp hq det0
      g.ac.symm g.ab g.bc.symm
  · exact ok _ _ _ j5 hr hq hp det0
      g.bc.symm g.ab.symm g.ac.symm
  · exact ok _ _ _ j6 (negBand hp) (negBand hq) (negBand hr) det0
      (by simpa only [eneg] using g.ab) (by simpa only [eneg] using g.bc) (by simpa only [eneg] using g.ac)
  · exact ok _ _ _ j7 (negBand hp) (negBand hr) (negBand hq) det0
      (by simpa only [eneg] using g.ac) (by simpa only [eneg] using g.bc.symm) (by simpa only [eneg] using g.ab)
  · exact ok _ _ _ j8 (negBand hq) (negBand hp) (negBand hr) det0
      (by simpa only [eneg] using g.ab.symm) (by simpa only [eneg] using g.ac) (by simpa only [eneg] using g.bc)
  · exact ok _ _ _ j9 (negBand hq) (negBand hr) (negBand hp) det0
      (by simpa only [eneg] using g.bc) (by simpa only [eneg] using g.ac.symm) (by simpa only [eneg] using g.ab.symm)
  · exact ok _ _ _ j10 (negBand hr) (negBand hp) (negBand hq) det0
      (by simpa only [eneg] using g.ac.symm) (by simpa only [eneg] using g.ab) (by simpa only [eneg] using g.bc.symm)
  · exact ok _ _ _ j11 (negBand hr) (negBand hq) (negBand hp) det0
      (by simpa only [eneg] using g.bc.symm) (by simpa only [eneg] using g.ab.symm) (by simpa only [eneg] using g.ac.symm)

theorem orderedCount (K : ℕ) : (activeKeys K).card = (classes K).card * 12 := by
  have eq : activeKeys K = (classes K).biUnion id := by
    ext a
    constructor
    · intro h
      exact Finset.mem_biUnion.mpr ⟨cls a,Finset.mem_image_of_mem cls h,memSelf _⟩
    · intro h
      obtain ⟨s,hs,ha⟩ := Finset.mem_biUnion.mp h
      exact memberActive hs ha
  have d : (↑(classes K) : Set ClassSet).PairwiseDisjoint id := by
    intro s hs t ht ne
    obtain ⟨p,_,q,_,r,_,g,rfl⟩ := memClass.mp hs
    obtain ⟨x,_,y,_,z,_,u,rfl⟩ := memClass.mp ht
    refine Finset.disjoint_left.mpr fun a hx hy => ne ?_
    exact ((clsMem g.closed).mp hx).symm.trans ((clsMem u.closed).mp hy)
  rw [eq,Finset.card_biUnion d]
  exact Finset.sum_const_nat (fun _ h => classTwelve h)

theorem exactPairs (K : ℕ) {ν : ℝ} (hv : 0 < ν) (hm : 12 ≤ m) :
    IsLeast {k : ℕ | ∃ J : Finset Key, J.card=k ∧ Works K m ν J} ((activeKeys K).card / 12) := by
  rw [orderedCount,Nat.mul_div_cancel _ (by decide : 0 < 12)]
  exact (exactThreshold K hv hm).1
end XL.Link
end

-- Source module Counter
namespace XL.Link
open Square
def lengthSq (p : Wave) : ℤ := p.1^2+p.2^2
def goodKey (K : ℕ) (p q : Wave) : Bool :=
  let r := -(p+q)
  decide (r.1.natAbs ≤ K ∧ r.2.natAbs ≤ K ∧
    p.2*q.1 ≠ p.1*q.2 ∧ lengthSq p ≠ lengthSq q ∧
    lengthSq q ≠ lengthSq r ∧ lengthSq p ≠ lengthSq r)
def ordered (K : ℕ) : ℕ :=
  ∑ p ∈ Box K, ∑ q ∈ Box K, if goodKey K p q then 1 else 0
def minimum (K : ℕ) := ordered K / 12
end XL.Link
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

theorem integerTest (K : ℕ) (p q : Wave) :
    goodKey K p q = true ↔ lastK (p,q) ∈ band K ∧ Active p q (lastK (p,q)) := by
  let r := lastK (p,q)
  have length (a b : Wave) : lengthSq a ≠ lengthSq b ↔ energy a ≠ energy b := by
    unfold lengthSq energy;norm_cast
  have dt : p.2*q.1 ≠ p.1*q.2 ↔ det p q ≠ 0 := by
    rw [det,sub_ne_zero];norm_cast
  have active : Active p q r ↔ det p q ≠ 0 ∧ energy p ≠ energy q ∧ energy q ≠ energy r ∧ energy p ≠ energy r :=
    ⟨fun h => ⟨h.nz,h.ab,h.bc,h.ac⟩,fun h => ⟨add_neg_cancel _,h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  change _ ↔ r ∈ band K ∧ Active p q r
  rw [active]
  simp only [goodKey,decide_eq_true_eq,length,dt,band,mem_ofPred_eq,r,lastK,and_assoc]

theorem enumeration (K : ℕ) : ordered K = (activeKeys K).card := by
  have eq : activeKeys K = ((Box K) ×ˢ (Box K)).filter (fun a => goodKey K a.1 a.2) := by
    ext a
    simp only [activeKeys,Finset.mem_filter,integerTest]
  rw [eq]
  calc
    _ = ∑ a ∈ (Box K) ×ˢ (Box K), (if goodKey K a.1 a.2 then 1 else 0 : ℕ) := by
      rw [Finset.sum_product]; rfl
    _ = _ := by simp only [Finset.sum_boole,Nat.cast_id]

theorem exactMinimum (K : ℕ) {ν : ℝ} (hv : 0 < ν) (hm : 12 ≤ m) :
    IsLeast {k : ℕ | ∃ J : Finset Key, J.card=k ∧ Works K m ν J} (minimum K) ∧
    ∃ J : Finset Key, J.card=minimum K ∧ (∀ a ∈ J, a ∈ activeKeys K) ∧
      Hits (band K) ↑J ∧ Single K m ν J := by
  rw [minimum,enumeration,orderedCount,Nat.mul_div_cancel _ (by decide : 0 < 12)]
  exact exactThreshold K hv hm
end XL.Link
end

-- Source module Collapse
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

variable {ν : ℝ} {J : Finset Key} {x : NS.Field}

theorem finiteNear {B : Type} [MetricSpace B] {a : B} {S : Set B} {g : B → ℝ}
    (c : Continuous g) (f : (g '' S).Finite) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, dist y a ≤ r → g y = g a := by
  let bad := g '' S \ {g a}
  have closed : IsClosed bad := (f.subset (sdiff_subset)).isClosed
  have inside : g a ∈ badᶜ := fun h => h.2 rfl
  have ev := c.continuousAt.eventually (closed.isOpen_compl.mem_nhds inside)
  obtain ⟨r,p,q⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨r/2,by positivity,fun y ys h => ?_⟩
  have hy : g y ∈ badᶜ := q (Metric.mem_ball.mpr (h.trans_lt (by linarith)))
  by_contra hn
  exact hy ⟨⟨y,ys,rfl⟩,hn⟩

theorem transferCont (K : ℕ) (J : Finset Key) (x : NS.Field) :
    Continuous (fun y : Shell K J x => rawT y.state) := by
  let f := fun (y : Shell K J x) (a : Key) => coeff a * prod y.state a
  have eq (y : Shell K J x) :
      rawT y.state = ∑ a ∈ Box K ×ˢ Box K, f y a := by
    change (∑' a, f y a) = _
    apply tsum_eq_sum
    intro a ha
    rw [Finset.mem_product,memBox,memBox] at ha
    by_cases h : a.1 ∈ band K
    · have h2 := fun l => ha ⟨h,l⟩
      simp [f,prod,y.init.2.2 _ h2]
    · simp [f,prod,y.init.2.2 _ h]
  simp_rw [eq]
  apply continuous_finsetSum
  intro a _
  exact continuous_const.mul (Complex.continuous_re.comp
    (((shellCont a.1).mul (shellCont a.2)).mul (shellCont (-(a.1+a.2)))))

theorem secondCont (hm : 12 ≤ m) (ν : ℝ) (J : Finset Key) (h : Initial K x) :
    Continuous (fun y : Shell K J x => (Jet2 ν y.state).2) := by
  obtain ⟨a,D⟩ := shellData J h m
  have B (z : Shell K J x) : Bound a z.state := fun k =>
    (mul_le_mul_of_nonneg_left (wle (m:=m) (j:=3) (by omega) k) (norm_nonneg _)).trans
      ((D.sob z).le k)
  have eq (y : Shell K J x) : (Jet2 ν y.state).2 =
      -64*(x F4).re + rawT y.state - 2*ν*moment squareW x := by
    rw [(corrected ν (B y) y.init.1 y.init.2.1).1,y.agrees.2.1,sameMom y.agrees.1]
  simp_rw [eq]
  exact (continuous_const.add (transferCont K J x)).sub continuous_const

theorem boundedCollapse (hv : 0 < ν) (hm : 12 ≤ m) :
    Works K m ν J ↔ Single K m ν J := by
  refine ⟨fun ok x h => ?_, singleWorks⟩
  obtain ⟨T,w,F,H,w0⟩ := shellSolve hv hm J h
  obtain ⟨M,G⟩ := F.sobolev hm H
  let s := liftFlow univ 4 ν w
  let a := base J h
  let r := fun (_ : Shell K J x) (_ : Fin 3) => (0:ℝ)
  let U := fun y : Shell K J x => Jet2 ν y.state
  have zero (y) : (s y).w 0 = y.state := (w0 y).1
  have first (y) (hy : dist y a ≤ 1) : NS.hidden 4 (s y) = U y := by
    have e := (G.sol y hy).eqn 0 ⟨le_rfl,F.time.le⟩
    change (s y).v 0 = rhs univ 4 ν ((s y).w 0) at e
    simp only [NS.hidden,Modes.obs,e,zero,U,Jet2]
  have fixed (y) (_ : dist y a ≤ 1) (_ : r y = r a) :
      report 4 (s y) = report 4 (s a) := by
    have z : (s a).w 0 = x := zero a
    simp only [report,Modes.obs,z,zero,inject,y.agrees.2.1,sameMom y.agrees.1]
  obtain ⟨ρ,hp,E⟩ := expansion G (by decide) first fixed
  obtain ⟨δ,p,k,t0,ht0,B⟩ := ok.family (f:=Shell.state)
    (fun y => y.init) shellCont (fun y => (w0 y).1) F H
  let d := min δ ρ
  have pd : 0 < d := lt_min p hp
  let b := basePath 4 ν s a
  have ex : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ l, Expansion (fiber r a d) (Target w) U
      (((4:ℤ):ℝ)^2) (2*ν) t l := by
    filter_upwards [Ioc_mem_nhdsGT hp] with t ht
    exact ⟨b,E d t (min_le_right _ _) ht.1 ht.2⟩
  have books : UniformBooks (fiber r a d) (Target w) := by
    refine ⟨k,t0,ht0,fun t ht hl => ?_⟩
    obtain ⟨book,g⟩ := B t ht hl
    exact ⟨book,fun y hy => g y ⟨y.agrees,hy.2.trans (min_le_left _ _)⟩⟩
  have fin := finiteNecessary (by positivity) ex books
  obtain ⟨z,pz,C⟩ := finiteNear (a:=a) (secondCont hm ν J h) fin
  refine ⟨min d z,min ρ (T/2),lt_min pd pz,lt_min hp (half_pos F.time),fun t ht hl => ?_⟩
  have window : 2*t ≤ T := by linarith [hl.trans (min_le_right _ _)]
  refine ⟨fun _ => path b (((4:ℤ):ℝ)^2) (2*ν) (U a),fun u init near same runs => ?_⟩
  let y : Shell K J x := ⟨u 0,init,same⟩
  have l : dist y a ≤ min d z := shellNear y h near
  have inF : y ∈ fiber r a d := ⟨rfl,l.trans (min_le_left _ _)⟩
  have sol := (w0 y).2.2.cut window
  have eq := PDEFlow.unique (by omega : 6 ≤ m) hv (by positivity : 0 ≤ 2*t) runs.2 sol.2
    runs.1 sol.1 (w0 y).1.symm
  have agreeU : U y = U a := Prod.ext (sameI same ν) (C y inF (l.trans (min_le_right _ _)))
  refine ⟨0,fun j hj => ?_⟩
  have step := E d t (min_le_right _ _) ht (hl.trans (min_le_left _ _)) y inF j hj
  rw [agreeU] at step
  have idy : outputEZ u j = forecast s y j := by
    have agree := eq (show j ∈ Icc 0 (2*t) from ⟨ht.le.trans hj.1,hj.2⟩)
    unfold outputEZ
    rw [agree];rfl
  rw [idy]
  exact ⟨step.1.trans (by linarith [pow_pos ht 3]),step.2.trans (by linarith [pow_pos ht 3])⟩
end XL.Link
end

-- Source module WorstCase
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set Anchor Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

open scoped Classical
variable {e d v p q r : Wave} {K m : ℕ} {u w : NS.Field}

variable {ν : ℝ} {J : Finset Key}

theorem worstCase (hv : 0 < ν) (hm : 12 ≤ m) (small : J.card < minimum K) :
    ∃ x : NS.Field, Initial K x ∧ ∃ T : ℝ, 0 < T ∧
      ∀ (k : ℕ) (d s : ℝ), 0 < d → 0 < s →
        ∃ h : ℝ, 0 < h ∧ h ≤ s ∧ 2*h ≤ T ∧
          ∀ book : Fin k → Code.Path, ∃ u : Trajectory,
            Initial K (u 0) ∧ Sob m d (u 0 - x) ∧ Match ↑J (u 0) x ∧
            Strong m u ∧ Runs m ν T u ∧
            ∀ i, ∃ t ∈ Icc h (2*h), ¬Code.close (outputEZ u t) (book i t) (h^3) := by
  have bad : ¬Works K m ν J := fun ok =>
    (not_le_of_gt small) ((exactMinimum K hv hm).1.2 ⟨J,rfl,ok⟩)
  unfold Works at bad
  push Not at bad
  obtain ⟨x,hx,cost⟩ := bad
  obtain ⟨T,ht,G⟩ := commonExistence hv hm J hx
  refine ⟨x,hx,T,ht,fun k d s hd hs => ?_⟩
  by_contra! can
  refine cost k ⟨d,min s (T/2),hd,lt_min hs (half_pos ht),?_⟩
  intro h hh l
  have cut : 2*h ≤ T := by linarith [l.trans (min_le_right _ _)]
  obtain ⟨book,B⟩ := can h hh (l.trans (min_le_left _ _)) cut
  refine ⟨book,fun u init near same runs => ?_⟩
  obtain ⟨v,v0,str,sol,_⟩ := G _ init same
  have temp := sol.cut cut
  have agree := PDEFlow.unique (by omega : 6 ≤ m) hv (by positivity : 0 ≤ 2*h)
    runs.2 temp.2 runs.1 temp.1 v0.symm
  obtain ⟨i,H⟩ := B v (v0.symm ▸ init) (by rw [v0];exact near) (by rw [v0];exact same) str sol
  refine ⟨i,fun t ht => ?_⟩
  have eq : outputEZ u t = outputEZ v t := by
    unfold outputEZ
    rw [agree (show t ∈ Icc 0 (2*h) from ⟨hh.le.trans ht.1,ht.2⟩)]
  rw [eq]
  exact H t ht

theorem singleBudget (K n : ℕ) (hv : 0 < ν) (hm : 12 ≤ m) :
    (∃ J : Finset Key, J.card ≤ n ∧ Single K m ν J) ↔ minimum K ≤ n := by
  rw [minimum,enumeration,orderedCount,Nat.mul_div_cancel _ (by decide : 0 < 12),
    ← boundedIff K n hv hm]
  simp only [boundedCollapse hv hm]
end XL.Link
end
