module

public import FiveModel
public import FiveProjection
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

-- Source module AuditScalar
noncomputable section
namespace XL.Link
open Square PDE NS PDEFlow Code Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

open Filter Topology
variable {B : Type} {S : Set B} {U : B → Pair} {Y : B → Code.Path} {a v : ℝ}

/- This audit extension adapts the finite packing and localization arguments
   of Obstruction and Collapse. Only scalar endpoint predictions are assumed. -/
theorem finiteScalar (hv : 0 < v) {k : ℕ} {u : ℝ}
    (first : ∀ x ∈ S, (U x).1 = u)
    (ex : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ b, Expansion S Y U a v h b)
    (hb : ∀ s : ℝ, 0 < s → ∃ h : ℝ, 0 < h ∧ h ≤ s ∧
        ∃ D : Fin k → ℝ, ∀ x ∈ S, ∃ i, |(Y x h).2 - D i| ≤ h^3) :
    ((fun x => (U x).2) '' S).Finite := by
  classical
  by_contra h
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

  obtain ⟨s,hs,Hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ex.and gaps)
  obtain ⟨h,hh,le,Z,H⟩ := hb s hs
  obtain ⟨⟨b,e⟩,sep⟩ := Hs (show h ∈ Ioc 0 s from ⟨hh,le⟩)
  let D := fun (i : Fin k) (_ : ℝ) => ((b h).1+h^2/2*u,Z i)
  have approx (i : t) : ∃ j, |i.val-(readout b a v h (D j h)).2| ≤ gain a v*h := by
    obtain ⟨x,hx,eq⟩ := sub i.property
    obtain ⟨j,hj⟩ := H x hx
    have h0 : h ∈ Icc h (2*h) := ⟨le_rfl,by linarith⟩
    have err := e x hx h h0
    have aux := err.1
    simp only [path, first x hx] at aux
    have ok : Code.close (Y x h) (D j h) (h^3) :=
      ⟨aux.trans (by linarith [pow_pos hh 3]),hj⟩
    obtain ⟨l,r⟩ := (decode hv hh err ok).2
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


variable {K m : ℕ} {ν : ℝ} {J : Finset Key} {x : NS.Field}

/-- Bounded scalar books on arbitrarily short horizons on one fixed ball. -/
def RecurrentZ (K m : ℕ) (ν : ℝ) (J : Finset Key) (x : NS.Field) :=
  ∃ (k : ℕ) (d : ℝ), 0 < d ∧ ∀ s : ℝ, 0 < s →
    ∃ h : ℝ, 0 < h ∧ h ≤ s ∧ ∃ D : Fin k → ℝ, ∀ u : Trajectory,
      Initial K (u 0) → Sob m d (u 0 - x) → Match ↑J (u 0) x →
      Strong m u → Runs m ν (2*h) u →
      ∃ i, |(outputEZ u h).2 - D i| ≤ h^3

theorem scalarCollapse (hv : 0 < ν) (hm : 12 ≤ m) (h : Initial K x) :
    RecurrentZ K m ν J x ↔ CostAt K m ν J x 1 := by
  refine ⟨fun ok => ?_, ?_⟩
  case refine_2 =>
    rintro ⟨d,s,hd,hs,A⟩
    refine ⟨1,d,hd,fun t ht => ?_⟩
    let j := min t s
    have hj : 0 < j := lt_min ht hs
    obtain ⟨book,g⟩ := A j hj (min_le_right _ _)
    refine ⟨j,hj,min_le_left _ _,fun i => (book i j).2,fun u ini near same _ run => ?_⟩
    obtain ⟨i,B⟩ := g u ini near same run
    exact ⟨i,(B j ⟨le_rfl,by linarith⟩).2⟩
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

  obtain ⟨k,d0,p0,A⟩ := ok
  obtain ⟨δ,p,C0⟩ := nearSob (x:=a) shellCont (fun y : Shell K J x => y.init.2.2) p0 m
  let d := min δ ρ
  have pd : 0 < d := lt_min p hp
  let b := basePath 4 ν s a
  have ex : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ l, Expansion (fiber r a d) (Target w) U
      (((4:ℤ):ℝ)^2) (2*ν) t l := by
    filter_upwards [Ioc_mem_nhdsGT hp] with t ht
    exact ⟨b,E d t (min_le_right _ _) ht.1 ht.2⟩

  have fin : ((fun y => (U y).2) '' fiber r a d).Finite := by
    apply finiteScalar (by positivity) (k:=k) (u:=(U a).1) _ ex
    · intro t ht
      obtain ⟨j,hj,jle,D,B⟩ := A (min t (T/2)) (lt_min ht (half_pos F.time))
      refine ⟨j,hj,jle.trans (min_le_left _ _),D,fun y hy => ?_⟩
      have cut : 2*j ≤ T := by linarith [jle.trans (min_le_right _ _ : min t (T/2) ≤ T/2)]
      obtain ⟨i,q⟩ := B (w y) (by rw [(w0 y).1];exact y.init)
        (by rw [(w0 y).1];exact C0 y (hy.2.trans (min_le_left _ _)))
        (by rw [(w0 y).1];exact y.agrees) (w0 y).2.1 ((w0 y).2.2.cut cut)
      exact ⟨i,q⟩
    · intro y _
      exact sameI y.agrees ν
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

theorem eventualScalarFailure (hv : 0 < ν) (hm : 12 ≤ m) (small : J.card < minimum K) :
    ∃ x : NS.Field, Initial K x ∧ ∃ T : ℝ, 0 < T ∧
      ∀ (k : ℕ) (d : ℝ), 0 < d → ∃ s : ℝ, 0 < s ∧
        ∀ h : ℝ, 0 < h → h ≤ s → 2*h ≤ T ∧
          ∀ D : Fin k → ℝ, ∃ u : Trajectory,
            Initial K (u 0) ∧ Sob m d (u 0 - x) ∧ Match ↑J (u 0) x ∧
            Strong m u ∧ Runs m ν T u ∧
            ∀ i, h^3 < |(outputEZ u h).2 - D i| := by
  have bad : ¬Single K m ν J := fun ok =>
    (not_le_of_gt small) ((exactMinimum K hv hm).1.2 ⟨J,rfl,singleWorks ok⟩)
  unfold Single at bad
  push Not at bad
  obtain ⟨x,hx,no⟩ := bad
  obtain ⟨T,ht,G⟩ := commonExistence hv hm J hx
  have prob := mt (scalarCollapse (J:=J) hv hm hx).mp no
  unfold RecurrentZ at prob
  push Not at prob
  refine ⟨x,hx,T,ht,fun k d hd => ?_⟩
  obtain ⟨s,hs,W⟩ := prob k d hd
  refine ⟨min s (T/2),lt_min hs (half_pos ht),fun h hh hl => ?_⟩
  have cut : 2*h ≤ T := by linarith [hl.trans (min_le_right _ _ : min s (T/2) ≤ T/2)]
  refine ⟨cut,fun D => ?_⟩
  obtain ⟨u,i,n,g,_,r,e⟩ := W h hh (hl.trans (min_le_left _ _)) D
  obtain ⟨v,v0,str,sol,_⟩ := G _ i g
  have temp := sol.cut cut
  have agree := PDEFlow.unique (by omega : 6 ≤ m) hv (by positivity : 0 ≤ 2*h)
    r.2 temp.2 r.1 temp.1 v0.symm
  refine ⟨v,v0.symm ▸ i,by rw [v0];exact n,by rw [v0];exact g,str,sol,?_⟩
  have eq : outputEZ v h = outputEZ u h := by
    unfold outputEZ
    rw [agree (show h ∈ Icc 0 (2*h) from ⟨hh.le,by linarith⟩)]
  rw [eq]
  exact e
end XL.Link
end

-- Source module GeometryX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
variable {I B : Type} {f g : (I → ℝ) → ℝ} {P Q : (I → ℝ) → Prop}

def Poly (f : (I → ℝ) → ℝ) := ∃ p : MvPolynomial I ℝ, ∀ x, MvPolynomial.eval x p = f x
def Def (P : (I → ℝ) → Prop) := IsSemialgebraic {x | P x}
theorem pc (r : ℝ) : Poly (I:=I) (fun _ => r) := ⟨.C r, fun x => by simp⟩
theorem px (i : I) : Poly (fun x : I → ℝ => x i) := ⟨.X i, fun x => by simp⟩
theorem Poly.add (h : Poly f) (k : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩
theorem Poly.sub (h : Poly f) (k : Poly g) : Poly (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩
theorem Poly.mul (h : Poly f) (k : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩
theorem Poly.pow (h : Poly f) (n : ℕ) : Poly (fun x => f x ^ n) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p^n,fun x => by rw [map_pow,hp]⟩
theorem Poly.neg (h : Poly f) : Poly (fun x => -f x) := by simpa using (pc 0).sub h
theorem Poly.le (h : Poly f) (k : Poly g) : Def (fun x => f x ≤ g x) := by
  obtain ⟨p,hp⟩ := k.sub h
  unfold Def
  simpa only [hp,sub_nonneg] using IsSemialgebraic.nonneg p
theorem Poly.eq (h : Poly f) (k : Poly g) : Def (fun x => f x = g x) := by
  obtain ⟨p,hp⟩ := h.sub k
  unfold Def
  simpa only [hp,sub_eq_zero] using IsSemialgebraic.eq_zero p
theorem Def.and (h : Def P) (k : Def Q) : Def (fun x => P x ∧ Q x) := IsSemialgebraic.inter h k
theorem Def.or (h : Def P) (k : Def Q) : Def (fun x => P x ∨ Q x) := IsSemialgebraic.union h k
theorem Def.not (h : Def P) : Def (fun x => ¬P x) := IsSemialgebraic.compl h
theorem Def.imp (h : Def P) (k : Def Q) : Def (fun x => P x → Q x) := by
  simpa only [imp_iff_not_or] using h.not.or k
theorem Poly.lt (h : Poly f) (k : Poly g) : Def (fun x => f x < g x) := by
  simpa using (k.le h).not
theorem Def.congr (h : Def P) (e : ∀ x, P x ↔ Q x) : Def Q := (show P = Q by ext x; exact e x) ▸ h
theorem polySum (s : Finset B) {a : B → (I → ℝ) → ℝ} (h : ∀ b, Poly (a b)) :
    Poly (fun x => ∑ b ∈ s, a b x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (pc (I:=I) 0)
  | @insert b s hb ih => simpa only [Finset.sum_insert hb] using (h b).add ih
theorem defAll (s : Finset B) {a : B → (I → ℝ) → Prop} (h : ∀ b, Def (a b)) :
    Def (fun x => ∀ b ∈ s, a b x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [Def] using (IsSemialgebraic.univ (σ:=I))
  | @insert b s hb ih =>
    simp only [Finset.forall_mem_insert]
    exact (h b).and ih
theorem defEx [Fintype B] {q : (I → ℝ) → (B → ℝ) → Prop}
    (h : Def (fun z : I ⊕ B → ℝ => q (fun i => z (.inl i)) (fun b => z (.inr b)))) :
    Def (fun x => ∃ y, q x y) := by
  exact IsSemialgebraic.exists_sum h
abbrev dropX (x : Option I → ℝ) := fun i => x (some i)
theorem Poly.lift (h : Poly f) : Poly (fun x => f (dropX x)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨MvPolynomial.rename some p,fun x => by rw [MvPolynomial.eval_rename];exact hp _⟩
theorem dEx {q : (I → ℝ) → ℝ → Prop}
    (h : Def (fun z : Option I → ℝ => q (dropX z) (z none))) :
    Def (fun x => ∃ t, q x t) := by
  exact IsSemialgebraic.exists_pt h
theorem dAll {q : (I → ℝ) → ℝ → Prop}
    (h : Def (fun z : Option I → ℝ => q (dropX z) (z none))) :
    Def (fun x => ∀ t, q x t) := by
  simpa only [not_exists,not_not] using (dEx (q:=fun x t => ¬q x t) h.not).not
end XR
end

-- Source module Germ
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}

abbrev small := 𝓝[>] (0:ℝ)
theorem side (p : MvPolynomial Unit ℝ) :
    (∀ᶠ t in small, 0 < MvPolynomial.eval (fun _ => t) p) ∨
    (∀ᶠ t in small, ¬ 0 < MvPolynomial.eval (fun _ => t) p) := by
  have rep : ∃ q : Polynomial ℝ, ∀ t, MvPolynomial.eval (fun _ => t) p = q.eval t := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨Polynomial.C a,fun t => by simp⟩
    | add a b h k =>
      obtain ⟨f,h⟩ := h
      obtain ⟨g,k⟩ := k
      exact ⟨f+g,fun t => by rw [map_add,h,k,Polynomial.eval_add]⟩
    | mul_X a i h =>
      obtain ⟨f,h⟩ := h
      exact ⟨f*Polynomial.X,fun t => by simp [h]⟩
  obtain ⟨q,h⟩ := rep
  simp_rw [h]
  by_cases z : q=0
  · right; simp [z]
  have cl : IsClosed ({x | q.IsRoot x} \ {0}) := (Polynomial.finite_setOfPred_isRoot z).sdiff.isClosed
  have ev : ∀ᶠ t in small, q.eval t ≠ 0 := by
    have H := cl.isOpen_compl.mem_nhds (show (0:ℝ) ∈ ({x | q.IsRoot x} \ {0})ᶜ by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds H, self_mem_nhdsWithin] with x hx h0
    exact fun eq => hx ⟨eq,ne_of_gt h0⟩
  obtain ⟨s,hs,G⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  have test : ∀ᶠ t in small, (0 < q.eval t ↔ 0 < q.eval s) := by
    filter_upwards [Ioc_mem_nhdsGT hs] with t ht
    have nz : ∀ u ∈ uIcc t s, q.eval u ≠ 0 := by
      rw [uIcc_of_le ht.2]
      exact fun u hu => G ⟨ht.1.trans_le hu.1,hu.2⟩
    constructor
    · exact Semialgebraic.pos_of_pos_of_no_root q nz
    · exact Semialgebraic.pos_of_pos_of_no_root q (by rw [uIcc_comm]; exact nz)
  by_cases a : 0 < q.eval s
  · exact Or.inl (test.mono fun _ t => t.mpr a)
  exact Or.inr (test.mono fun _ t => mt t.mp a)

def Unary (q : ℝ → Prop) := Def (fun x : Unit → ℝ => q (x ()))
theorem decideGerm {q : ℝ → Prop} (hq : Unary q) :
    (∀ᶠ t in small, q t) ∨ (∀ᶠ t in small, ¬q t) := by
  suffices ∀ S : Set (Unit → ℝ), IsSemialgebraic S →
      (∀ᶠ t in small, (fun _ => t) ∈ S) ∨ (∀ᶠ t in small, (fun _ => t) ∉ S) from this _ hq
  intro S hs
  induction hs with
  | pos p => exact side p
  | compl _ h =>
    rcases h with h | h
    · exact Or.inr (h.mono fun _ t g => g t)
    · exact Or.inl h
  | inter _ _ h k =>
    rcases h with h|h
    · rcases k with k|k
      · exact Or.inl (h.and k)
      · exact Or.inr (k.mono fun _ t g => t g.2)
    exact Or.inr (h.mono fun _ t g => t g.1)

def Graph (w : ℝ → ℝ) := ∀ {I : Type} {f g : (I → ℝ) → ℝ}, Poly f → Poly g →
  Def (fun x => w (f x) = g x)
variable {w : ℝ → ℝ}
theorem Graph.test (h : Graph w) {q : ℝ → ℝ → Prop}
    (a : ∀ {I : Type} {f g : (I → ℝ) → ℝ}, Poly f → Poly g → Def (fun x => q (f x) (g x))) :
    Unary (fun t => q t (w t)) := by
  have H := dEx (I:=Unit) (q:=fun x y => w (x ()) = y ∧ q (x ()) y)
      ((h (px (some ())) (px none)).and (a (px (some ())) (px none)))
  unfold Unary
  simpa only [exists_eq_left'] using H

def point (d z : ℝ) : Bool → ℝ := fun b => if b then d else z
theorem graphRoot (h : Graph w) : ∃ p : MvPolynomial Bool ℝ, p ≠ 0 ∧
    ∃ᶠ d in small, MvPolynomial.eval (point d (w d)) p = 0 := by
  by_contra! no
  have stable (S : Set (Bool → ℝ)) (hs : IsSemialgebraic S) :
      ∀ᶠ d in small, ∀ᶠ z in 𝓝 (w d), (point d z ∈ S ↔ point d (w d) ∈ S) := by
    induction hs with
    | pos p =>
      change ∀ᶠ d in small, ∀ᶠ z in 𝓝 (w d), (0 < MvPolynomial.eval (point d z) p ↔
        0 < MvPolynomial.eval (point d (w d)) p)
      by_cases zp : p=0
      · simp [zp]
      have ne : ∀ᶠ d in small, MvPolynomial.eval (point d (w d)) p ≠ 0 := no p zp
      filter_upwards [ne] with d hd
      have cp : Continuous (point d) := continuous_pi fun b => by cases b <;> simp [point,continuous_const,continuous_id']
      have c := (p.continuous_eval.comp cp).continuousAt (x:=w d)
      rcases lt_or_gt_of_ne hd with l|l
      · exact (c.eventually (gt_mem_nhds l)).mono fun _ e => iff_of_false (not_lt.mpr (le_of_lt e)) (not_lt.mpr l.le)
      exact (c.eventually (lt_mem_nhds l)).mono fun _ e => iff_of_true e l
    | compl _ ih => exact ih.mono fun _ g => g.mono fun _ z => not_congr z
    | inter _ _ i j => exact (i.and j).mono fun _ g =>
        (g.1.and g.2).mono fun _ z => and_congr z.1 z.2
  obtain ⟨d,H⟩ := (stable _ (h (px true) (px false))).exists
  have t : ∀ᶠ z in 𝓝[>] (w d), w d = z :=
    (eventually_nhdsWithin_of_eventually_nhds H).mono fun z G => G.mpr rfl
  obtain ⟨z,e,l⟩ := (t.and self_mem_nhdsWithin).exists
  exact (ne_of_lt l) e
end XR
end

-- Source module BalanceX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}

theorem pair (s : Finset I) (a : I → ℝ) (ne : s.Nonempty)
    (nz : ∀ i ∈ s, a i ≠ 0) (z : ∑ i ∈ s, a i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ |a j| ≤ |a i| ∧ |a i| ≤ (s.card:ℝ)*|a j| := by
  obtain ⟨i,hi,m⟩ := s.exists_max_image (fun i => |a i|) ne
  have E := Finset.sum_erase_eq_sub (f:=a) hi
  rw [z,zero_sub] at E
  have hn : (s.erase i).Nonempty := by
    by_contra e
    rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty] at E
    exact nz i hi (by linarith)
  obtain ⟨j,hj,b⟩ := (s.erase i).exists_max_image (fun u => |a u|) hn
  obtain ⟨ji,js⟩ := Finset.mem_erase.mp hj
  refine ⟨i,hi,j,js,ji.symm,m j js,?_⟩
  have t := (Finset.abs_sum_le_sum_abs a (s.erase i)).trans
    (Finset.sum_le_card_nsmul _ _ _ b)
  rw [E,abs_neg,nsmul_eq_mul] at t
  exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le (s:=s) (a:=i)) (abs_nonneg _))

theorem chooseOften (s : Finset I) (R : ℝ → I → Prop)
    (h : ∃ᶠ t in small, ∃ i ∈ s, R t i) :
    ∃ i ∈ s, ∃ᶠ t in small, R t i := by
  by_contra! e
  have E : ∀ᶠ t in small, ∀ i ∈ s, ¬ R t i := by rw [eventually_all_finset];exact e
  exact h (E.mono fun t q ⟨i,hi,a⟩ => q i hi a)

abbrev Exp := Bool →₀ ℕ
def term (p : MvPolynomial Bool ℝ) (i : Exp) (x y : ℝ) :=
  p.coeff i * (x^(i true) * y^(i false))
def mass (p : MvPolynomial Bool ℝ) (i : Exp) (x y : ℝ) :=
  |p.coeff i| * x^(i true) * y^(i false)
def near (p : MvPolynomial Bool ℝ) (i j : Exp) (x y : ℝ) :=
  mass p j x y ≤ mass p i x y ∧ mass p i x y ≤ (p.support.card:ℝ) * mass p j x y
variable {w : ℝ → ℝ}
theorem fixedPair (G : Graph w) (pos : ∀ᶠ t in small, 0 < w t) :
    ∃ (i j : Exp) (A B M : ℝ), i ≠ j ∧ 0 < A ∧ 0 < B ∧ 0 < M ∧
    ∀ᶠ x in small, B*x^(j true)*w x^(j false) ≤ A*x^(i true)*w x^(i false) ∧
       A*x^(i true)*w x^(i false) ≤ M*(B*x^(j true)*w x^(j false)) := by
  obtain ⟨p,hp,H⟩ := graphRoot G
  have nz : ∀ i ∈ p.support, p.coeff i ≠ 0 := fun _ h => MvPolynomial.mem_support_iff.mp h
  have ne : p.support.Nonempty := Finset.ne_empty_iff_nonempty.mp (by simpa using hp)
  have ex : ∃ᶠ x in small, ∃ i ∈ p.support, ∃ j ∈ p.support, i ≠ j ∧ near p i j x (w x) := by
    apply (H.and_eventually (pos.and self_mem_nhdsWithin)).mono
    rintro x ⟨h,hw,hx⟩
    change 0 < x at hx
    have eq : ∑ i ∈ p.support, term p i x (w x) = 0 := by
      simpa only [MvPolynomial.eval_eq', Fintype.prod_bool,point, ite_true,Bool.false_eq_true,
        ite_false, term] using h
    obtain ⟨i,hi,j,hj,d,t⟩ := pair _ _ ne (fun u hu => mul_ne_zero (nz u hu)
      (by positivity)) eq
    refine ⟨i,hi,j,hj,d,?_⟩
    simpa only [near,mass,term,abs_mul,abs_pow,abs_of_pos hx,abs_of_pos hw,mul_assoc] using t
  obtain ⟨i,hi,s⟩ := chooseOften p.support (fun x i => ∃ j ∈ p.support, i ≠ j ∧ near p i j x (w x)) ex
  obtain ⟨j,hj,q⟩ := chooseOften p.support (fun x j => i ≠ j ∧ near p i j x (w x)) s
  refine ⟨i,j,|p.coeff i|,|p.coeff j|,p.support.card,q.exists.choose_spec.1,abs_pos.mpr (nz i hi),
    abs_pos.mpr (nz j hj),by exact_mod_cast Finset.card_pos.mpr ne,?_⟩
  have d : Unary (fun t => near p i j t (w t)) := by
    apply G.test (q:=near p i j)
    intro I f g hf hg
    have v (l : Exp) : Poly (fun x => mass p l (f x) (g x)) :=
      ((pc _).mul (hf.pow _)).mul (hg.pow _)
    exact ((v j).le (v i)).and ((v i).le ((pc _).mul (v j)))
  exact (decideGerm d).resolve_right (q.mono fun _ a => a.2)
end XR
end

-- Source module GrowthX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}

variable {w : ℝ → ℝ}
def Rate (w : ℝ → ℝ) (r : ℝ) :=
  ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ᶠ t in small, l*t^r ≤ w t ∧ w t ≤ L*t^r
theorem degreeOrder {A B D : ℝ} {a b i j : ℕ} (p : 0 < A) (q : 0 < B) (r : 0 < D)
    (u : ∀ᶠ t in small, 0 < w t ∧ w t ≤ D*t)
    (v : ∀ᶠ t in small, A*t^a*w t^i ≤ B*t^b*w t^j) (h : i ≤ j) :
    b+(j-i) ≤ a := by
  by_contra! no
  obtain ⟨x,⟨hx,lt⟩,⟨y,z⟩,m⟩ := ((show ∀ᶠ x in small, x ∈ Ioo (0:ℝ) (min 1 (A/(B*D^(j-i)))) from Ioo_mem_nhdsGT (show (0:ℝ) < min 1 (A/(B*D^(j-i))) by positivity)
    ).and (u.and v)).exists
  have sm := (lt_min_iff.mp lt)
  apply (not_le.mpr ((lt_div_iff₀ (by positivity)).mp sm.2))
  apply le_of_mul_le_mul_right _ (show 0 < x^a*w x^i by positivity)
  calc
    _ = A*x^a*w x^i := by ring
    _ ≤ _ := m
    _ = B*x^b*w x^(j-i)*w x^i := by rw [mul_assoc (B*x^b),← pow_add,Nat.sub_add_cancel h]
    _ ≤ B*x^b*(D*x)^(j-i)*w x^i := by gcongr
    _ = B*D^(j-i)*x^(b+(j-i))*w x^i := by rw [pow_add,mul_pow]; ring
    _ ≤ B*D^(j-i)*x^(a+1)*w x^i := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le sm.1.le no) (by positivity)) (by positivity)
    _ = _ := by ring

theorem orderedRate {A B C D : ℝ} {a b i j : ℕ} (p : 0 < A) (q : 0 < B) (r : 0 < C)
    (s : 0 < D) (u : ∀ᶠ t in small, 0 < w t ∧ w t ≤ D*t)
    (v : ∀ᶠ t in small, A*t^a*w t^i ≤ B*t^b*w t^j)
    (v' : ∀ᶠ t in small, B*t^b*w t^j ≤ C*t^a*w t^i)
    (h : i ≤ j) (ne : a = b → i ≠ j) :
    ∃ m n : ℕ, 0 < n ∧ n ≤ m ∧ Rate w ((m:ℝ)/n) := by
  have k := degreeOrder p q s u v h
  have ij : i < j := by
    by_contra! g
    exact ne (by have := degreeOrder q r s u v' g;omega) (by omega)
  let m := a-b
  let n := j-i
  have pn : 0 < n := by unfold n;omega
  have nr : (0:ℝ) < n := by positivity
  have ba : b+(a-b)=a := by omega
  have ji : i+(j-i)=j := by omega
  refine ⟨m,n,pn,by unfold n m;omega, (A/B)^((1:ℝ)/n),(C/B)^((1:ℝ)/n),
    by positivity,by positivity,?_⟩
  filter_upwards [u,v,v',self_mem_nhdsWithin] with x hx h1 h2 h3
  change 0 < x at h3
  have yy := hx.1
  have eq (R : ℝ) (hr : 0 < R) :
      ((R/B)^((1:ℝ)/n) * x^((m:ℝ)/n))^n = (R/B)*x^m := by
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast h3.le,
      div_mul_cancel₀ _ nr.ne',div_mul_cancel₀ _ nr.ne',Real.rpow_one,Real.rpow_natCast]
  have e1 (R : ℝ) : (R/B*x^m)*(B*x^b*w x^i) = R*x^a*w x^i := by
    conv_rhs => rw [←ba,pow_add]
    unfold m
    field_simp
  have e2 : w x^n*(B*x^b*w x^i) = B*x^b*w x^j := by
    conv_rhs => rw [← ji,pow_add]
    unfold n
    ring
  constructor
  · apply le_of_pow_le_pow_left₀ pn.ne' yy.le
    rw [eq A p]
    exact le_of_mul_le_mul_right (by rw [e1,e2];exact h1) (show 0 < B*x^b*w x^i by positivity)
  · apply le_of_pow_le_pow_left₀ pn.ne' (by positivity)
    rw [eq C r]
    exact le_of_mul_le_mul_right (by rw [e1,e2];exact h2) (show 0 < B*x^b*w x^i by positivity)

theorem powerLaw (G : Graph w) {D : ℝ} (s : 0 < D)
    (u : ∀ᶠ t in small, 0 < w t ∧ w t ≤ D*t) :
    ∃ m n : ℕ, 0 < n ∧ n ≤ m ∧ Rate w ((m:ℝ)/n) := by
  obtain ⟨i,j,A,B,M,ne,p,q,r,e⟩ := fixedPair G (u.mono fun _ h => h.1)
  have f : ∀ᶠ t in small, A*t^(i true)*w t^(i false) ≤ M*B*t^(j true)*w t^(j false) :=
    e.mono fun t h => by simpa only [mul_assoc] using h.2
  have g := e.mono fun t h => h.1
  have neq : i true = j true → i false ≠ j false := fun a b => ne (Finsupp.ext (by rintro (_|_) <;> assumption))
  rcases le_total (j false) (i false) with h|h
  · exact orderedRate q p (mul_pos r q) s u g f h (fun a b => neq a.symm b.symm)
  exact orderedRate p (mul_pos r q) (mul_pos r p) s u f
    (g.mono fun t w => by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left w r.le) h neq
end XR
end

-- Source module IntervalX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}

variable {w : ℝ → ℝ}
theorem Graph.cont (hw : Graph w) : Unary (fun d => ContinuousAt w d) := by
  let T (a b : ℝ) := ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ,
      dist x a < r → ∀ y : ℝ, w x = y → dist y b < e
  have E (a : ℝ) : T a (w a) ↔ ContinuousAt w a := by
    simp only [T,Metric.continuousAt_iff,forall_eq']
  suffices U : ∀ {I : Type} {f g : (I → ℝ) → ℝ}, Poly f → Poly g → Def (fun x => T (f x) (g x)) from
    (hw.test (q:=T) U : Def _).congr (fun z => E (z ()))
  intro I f g p q
  have distL {I : Type} {f g r : (I → ℝ) → ℝ} (p : Poly f) (q : Poly g) (c : Poly r) :
      Def (fun x => dist (f x) (g x) < r x) := by
    simp_rw [Real.dist_eq, abs_lt]
    exact (c.neg.lt (p.sub q)).and ((p.sub q).lt c)
  unfold T
  apply dAll
  apply Def.imp ((pc 0).lt (px none))
  apply dEx
  apply Def.and ((pc 0).lt (px none))
  apply dAll
  apply Def.imp (distL (px none) p.lift.lift.lift (px (some none)))
  apply dAll
  exact (hw (px (some none)) (px none)).imp
    (distL (px none) q.lift.lift.lift.lift (px (some (some (some none)))))

theorem Graph.reg (hw : Graph w) (mono : Monotone w) :
    ∀ᶠ t in small, ContinuousAt w t := by
  refine (decideGerm hw.cont).resolve_right fun h => ?_
  obtain ⟨s,hs,A⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  have sub : Ioo (0:ℝ) s ⊆ {x | ¬ ContinuousAt w x} :=
    fun _ e => A ⟨e.1,e.2.le⟩
  have e := (mono.countable_not_continuousAt.mono sub).measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo,sub_zero] at e
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr hs)) e

def Att (S : ℝ → ℝ → Prop) := ∀ {I : Type} {f g : (I → ℝ) → ℝ}, Poly f → Poly g →
  Def (fun x => S (f x) (g x))

theorem graphOfMax {S : ℝ → ℝ → Prop} (d : Att S)
    (mx : ∀ t, IsGreatest {y | S t y} (w t)) : Graph w := by
  intro I f g a b
  apply ((d a b).and (dAll (q:=fun x y => S (f x) y → y ≤ g x)
      ((d a.lift (px none)).imp ((px none).le b.lift)))).congr
  intro z
  exact ⟨fun h => (mx _).unique (show IsGreatest {y | S (f z) y} (g z) from
    ⟨h.1,fun j hj => h.2 j hj⟩), fun e => by rw [←e];exact ⟨(mx _).1,fun j u => (mx _).2 u⟩⟩

theorem intervalLaw {S : ℝ → ℝ → Prop} (d : Att S)
    (mx : ∀ t, IsGreatest {y | S t y} (w t)) (mono : Monotone w)
    (sm : ∀ t t' y, t ≤ t' → S t y → S t' y)
    (zero : w 0 = 0) {D : ℝ} (hd : 0 < D)
    (lin : ∀ᶠ t in small, w t ≤ D*t) :
    (∀ᶠ t in small, w t = 0) ∨ ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧
      Rate w ((a:ℝ)/b) ∧ ∀ᶠ t in small, ∀ z ∈ Icc 0 (w t), S t z := by
  have G : Graph w := graphOfMax d mx
  rcases decideGerm (G.test (q:=fun _ v => v=0) (fun _ q => q.eq (pc 0))) with g|g
  · exact Or.inl g
  have nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t := zero ▸ mono ht
  have pos : ∀ᶠ t in small, 0 < w t ∧ w t ≤ D*t := by
    filter_upwards [g,lin,self_mem_nhdsWithin] with t n l ht
    exact ⟨lt_of_le_of_ne (nn t (le_of_lt ht)) (Ne.symm n),l⟩
  obtain ⟨m,n,hn,b,p⟩ := powerLaw G hd pos
  obtain ⟨s,hs,c⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (G.reg mono)
  obtain ⟨v,hv,L⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp lin
  right
  refine ⟨m,n,hn,b,p,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hs] with t ht
  have cw : ContinuousOn w (Icc 0 t) := by
    intro x h
    rcases h.1.eq_or_lt with he|hl
    · subst x
      apply Metric.continuousWithinAt_iff.mpr
      intro ε e
      refine ⟨min v (ε/D),lt_min hv (div_pos e hd),fun y hy r => ?_⟩
      rw [Real.dist_eq,zero,sub_zero,abs_of_nonneg (nn y hy.1)]
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1] at r
      rcases hy.1.eq_or_lt with eq|lt
      · rwa [←eq,zero]
      exact lt_of_le_of_lt (L (show y ∈ Ioc 0 v from ⟨lt,(lt_min_iff.mp r).1.le⟩))
        (by rw [mul_comm];exact (lt_div_iff₀ hd).mp (lt_min_iff.mp r).2)
    exact (c (show x ∈ Ioc 0 s from ⟨hl,h.2.trans ht.2⟩) : ContinuousAt w x).continuousWithinAt
  intro z hz
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc ht.1.le cw (show z ∈ Icc (w 0) (w t) by rwa [zero])
  exact sm x t _ hx.2 (mx x).1
end XR
end

-- Source module ArrayX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

abbrev V (K : ℕ) := (↥(Box K) × Bool) → ℝ
def wire (v : V K) (p : Wave) : ℂ :=
  if h : p ∈ Box K then ⟨v (⟨p,h⟩,true),v (⟨p,h⟩,false)⟩ else 0
def read (K : ℕ) (u : NS.Field) : V K :=
  fun i => if i.2 then (u i.1).re else (u i.1).im
theorem retrieve {u : NS.Field} (hu : Supported (band K) u) : wire (read K u) = u := by
  funext p
  by_cases e : p ∈ Box K
  · simp [wire,read,e]
  · simp [wire,e,hu p (mt memBox.mpr e)]
theorem limited (v : V K) : Supported (band K) (wire v) := by
  intro p h; simp [wire,mt memBox.mp h]
theorem entry (v : V K) (p : ↥(Box K)) :
    wire v p = ⟨v (p,true),v (p,false)⟩ := dite_eq_left p.2
def sqcost (K m : ℕ) (u x : NS.Field) :=
  ∑ p ∈ Box K, ‖u p - x p‖^2 * (W m p)^2
def ok (m : ℕ) (J : Finset Key) (x : NS.Field) (d : ℝ) (v : V K) :=
  Initial K (wire v) ∧ Match ↑J (wire v) x ∧ Sob m d (wire v - x)
def Ach (K m : ℕ) (J : Finset Key) (x : NS.Field) (d y : ℝ) :=
  (d < 0 ∧ y = 0) ∨ ∃ v : V K, ok m J x d v ∧ |rawT (wire v) - rawT x| = y
theorem ok_iff (hx : Initial K x) (m : ℕ) (J : Finset Key) (d : ℝ) (v : V K) :
    ok m J x d v ↔ (∀ p ∈ Box K, wire v (-p) = conj (wire v p)) ∧ wire v 0 = 0 ∧
    (∀ p ∈ Box K, ‖wire v p‖^2 = ‖x p‖^2) ∧ (wire v F4).re = (x F4).re ∧
    (adv (wire v) F4).re = (adv x F4).re ∧ (∀ a ∈ J, Link.prod (wire v) a = Link.prod x a) ∧
    0 ≤ d ∧ sqcost K m (wire v) x ≤ d^2 := by
  constructor
  · rintro ⟨⟨re,z,_⟩,⟨pow,f,g,pr⟩,s⟩
    refine ⟨fun p _ => re p,z,fun p _ => by rw [pow],f,g,pr,s.pos,?_⟩
    simpa only [sqcost, Pi.sub_apply,mul_pow] using s.partials (Box K)
  rintro ⟨re,z,pow,f,g,pr,h,l⟩
  refine ⟨⟨?_,z,limited v⟩,⟨?_,f,g,pr⟩,finiteSob (K:=K) ?_ h ?_⟩
  · intro p
    by_cases a : p ∈ Box K
    · exact re p a
    have n : p ∉ band K := mt memBox.mpr a
    have r : -p ∉ band K := fun e => n (by simpa using negBand e)
    simp [limited v p n,limited v (-p) r]
  · intro p
    by_cases a : p ∈ Box K
    · nlinarith [pow p a,norm_nonneg (wire v p),norm_nonneg (x p)]
    have n := mt memBox.mpr a
    rw [limited v p n,hx.2.2 p n]
  · intro p e; simp [limited v p e,hx.2.2 p e]
  · simpa only [sqcost, Pi.sub_apply,mul_pow] using l

theorem rawSum (v : V K) :
    rawT (wire v) = ∑ a ∈ Box K ×ˢ Box K, coeff a * Link.prod (wire v) a := by
  change (∑' a, coeff a * Link.prod (wire v) a) = _
  apply tsum_eq_sum
  intro a ha
  rw [Finset.mem_product] at ha
  by_cases e : a.1 ∈ Box K
  · simp [Link.prod,limited v a.2 (mt memBox.mpr (fun k => ha ⟨e,k⟩))]
  simp [Link.prod,limited v a.1 (mt memBox.mpr e)]

theorem advSum (v : V K) :
    (adv (wire v) F4).re = ∑ p ∈ Box K, (NS.term (wire v) F4 p).re := by
  unfold adv
  rw [tsum_eq_sum (s:=Box K) (fun p h => by simp [NS.term, limited v p (mt memBox.mpr h)]),
      Complex.re_sum]

theorem nearRead {v : V K} {d : ℝ} (h : ok m J x d v) :
    dist v (read K x) ≤ d := by
  apply (dist_pi_le_iff h.2.2.pos).mpr
  rintro ⟨p,b⟩
  have t := (le_mul_of_one_le_right (norm_nonneg _) (w1 m (p : Wave))).trans (h.2.2.le p)
  rw [Pi.sub_apply,entry] at t
  cases b
  · exact (Complex.abs_im_le_norm _).trans t
  · exact (Complex.abs_re_le_norm _).trans t
end XR
end

-- Source module PolynomialX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

def PC (f : (I → ℝ) → ℂ) :=
  Poly (fun x => (f x).re) ∧ Poly (fun x => (f x).im)
variable {f g : (I → ℝ) → ℂ} {v : (I → ℝ) → V K}
theorem cc (z : ℂ) : PC (I:=I) (fun _ => z) := ⟨pc _,pc _⟩
theorem PC.mul (a : PC f) (b : PC g) : PC (fun x => f x * g x) := by
  simp only [PC,Complex.mul_re,Complex.mul_im]
  exact ⟨(a.1.mul b.1).sub (a.2.mul b.2),(a.1.mul b.2).add (a.2.mul b.1)⟩
theorem PC.conjug (a : PC f) : PC (fun x => conj (f x)) := ⟨a.1,a.2.neg⟩
theorem PC.sub (a : PC f) (b : PC g) : PC (fun x => f x - g x) :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩
theorem PC.eq (a : PC f) (b : PC g) : Def (fun x => f x = g x) :=
  ((a.1.eq b.1).and (a.2.eq b.2)).congr (fun _ => Complex.ext_iff.symm)
theorem PC.norm (a : PC f) : Poly (fun x => ‖f x‖^2) := by
  simp_rw [Complex.sq_norm,Complex.normSq_apply]
  exact (a.1.mul a.1).add (a.2.mul a.2)

theorem pWire (h : ∀ i, Poly (fun x => v x i)) (k : Wave) :
    PC (fun x => wire (v x) k) := by
  by_cases a : k ∈ Box K
  · simp only [wire,dite_eq_left a];exact ⟨h _,h _⟩
  simp only [wire,dite_eq_right a];exact cc _
theorem pProd (h : ∀ i, Poly (fun x => v x i)) (a : Key) :
    Poly (fun x => Link.prod (wire (v x)) a) :=
  (((pWire h a.1).mul (pWire h a.2)).mul (pWire h _)).1
theorem pTransfer (h : ∀ i, Poly (fun x => v x i)) :
    Poly (fun x => rawT (wire (v x))) := by
  simp_rw [rawSum]
  exact polySum _ (fun i => (pc _).mul (pProd h i))
theorem pAdv (h : ∀ i, Poly (fun x => v x i)) :
    Poly (fun x => (adv (wire (v x)) F4).re) := by
  simp_rw [advSum]
  apply polySum
  intro i
  exact ((cc _).mul ((pWire h i).mul (pWire h _))).1
theorem pCost (m : ℕ) (u : NS.Field) (h : ∀ i, Poly (fun x => v x i)) :
    Poly (fun x => sqcost K m (wire (v x)) u) :=
  polySum _ (fun i => ((pWire h i).sub (cc (u i))).norm.mul (pc _))

theorem polyOk (hx : Initial K x) (m : ℕ) (J : Finset Key) {d : (I → ℝ) → ℝ}
    (a : Poly d) (h : ∀ i, Poly (fun x => v x i)) :
    Def (fun z => ok m J x (d z) (v z)) := by
  simp_rw [ok_iff hx]
  refine Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ ?_))))))
  · exact defAll _ (fun p => (pWire h _).eq (pWire h p).conjug)
  · exact (pWire h 0).eq (cc 0)
  · exact defAll _ (fun p => (pWire h p).norm.eq (pc _))
  · exact (pWire h _).1.eq (pc _)
  · exact (pAdv h).eq (pc _)
  · exact defAll _ (fun b => (pProd h b).eq (pc _))
  · exact (pc 0).le a
  exact (pCost m x h).le (a.pow 2)

theorem attainedDef (hx : Initial K x) (m : ℕ) (J : Finset Key) :
    Att (Ach K m J x) := by
  intro I f g p q
  apply Def.or ((p.lt (pc 0)).and (q.eq (pc 0)))
  apply defEx
  have H (i : ↥(Box K) × Bool) : Poly (fun z : I ⊕ (↥(Box K) × Bool) → ℝ => z (.inr i)) := px _
  have re {f : (I → ℝ) → ℝ} (h : Poly f) :
      Poly (fun z : I ⊕ (↥(Box K) × Bool) → ℝ => f (fun i => z (.inl i))) := by
    obtain ⟨a,b⟩ := h
    exact ⟨MvPolynomial.rename Sum.inl a,fun z => by rw [MvPolynomial.eval_rename];exact b _⟩
  let v := fun z : I ⊕ (↥(Box K) × Bool) → ℝ => fun i => z (.inr i)
  apply Def.and (polyOk (v:=v) hx m J (re p) H)
  have U := (pTransfer (v:=v) H).sub (pc (rawT x))
  refine (((pc 0).le (re q)).and ((U.pow 2).eq ((re q).pow 2))).congr ?_
  intro z
  exact (show ∀ a b : ℝ, (0 ≤ b ∧ a^2=b^2) ↔ |a|=b by
    intro a b
    constructor
    · rintro ⟨b0,e⟩
      nlinarith [sq_abs a,abs_nonneg a]
    rintro rfl; exact ⟨abs_nonneg _,(sq_abs _).symm⟩) _ _

theorem Poly.diff [Fintype I] {f : (I → ℝ) → ℝ} (h : Poly f) : Differentiable ℝ f := by
  obtain ⟨a,e⟩ := h
  rw [← funext e]
  clear e
  induction a using MvPolynomial.induction_on with
  | C a => simp
  | add p q l r => simp only [map_add]; exact l.add r
  | mul_X p i l => simp only [map_mul,MvPolynomial.eval_X];exact l.mul (by fun_prop)
end XR
end

-- Source module WidthX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem closedAll {X : Type} [TopologicalSpace X] (s : Finset I) {a : I → X → Prop}
    (h : ∀ i, IsClosed {v | a i v}) : IsClosed {v | ∀ i ∈ s, a i v} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => h i

theorem okClosed (hx : Initial K x) (m : ℕ) (J : Finset Key) (d : ℝ) :
    IsClosed {v : V K | ok m J x d v} := by
  have H (i) : Poly (fun v : V K => v i) := px _
  have c (p : Wave) : Continuous (fun v : V K => wire v p) := by
    have r := (pWire (v:=id) H p).1.diff.continuous
    have i := (pWire (v:=id) H p).2.diff.continuous
    exact Complex.continuous_ofReal.comp r |>.add
      ((Complex.continuous_ofReal.comp i).mul continuous_const) |>.congr
        (fun v => Complex.re_add_im _)
  simp_rw [ok_iff hx]
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
    (IsClosed.and ?_ (IsClosed.and ?_ ?_))))))
  · exact closedAll _ fun p => isClosed_eq (c _) (continuous_star.comp (c p))
  · exact isClosed_eq (c _) continuous_const
  · exact closedAll _ fun p => isClosed_eq ((c p).norm.pow 2) continuous_const
  · exact isClosed_eq (Complex.continuous_re.comp (c _)) continuous_const
  · exact isClosed_eq (pAdv (v:=id) H).diff.continuous continuous_const
  · exact closedAll _ fun p => isClosed_eq (pProd (v:=id) H p).diff.continuous continuous_const
  · exact isClosed_le continuous_const continuous_const
  exact isClosed_le (pCost (v:=id) m x H).diff.continuous continuous_const
theorem okRead (hx : Initial K x) (m : ℕ) (J : Finset Key) {d : ℝ} (hd : 0 ≤ d) :
    ok m J x d (read K x) := by
  unfold ok
  rw [retrieve hx.2.2]
  refine ⟨hx,reflMatch _ _,finiteSob (K:=K) ?_ hd ?_⟩
  · intro p _;simp
  simp [sq_nonneg]
theorem attMax (hx : Initial K x) (m : ℕ) (J : Finset Key) (d : ℝ) :
    ∃ z, IsGreatest {y | Ach K m J x d y} z := by
  rcases lt_or_ge d 0 with l|l
  · refine ⟨0,Or.inl ⟨l,rfl⟩,?_⟩
    rintro y (⟨_,rfl⟩|⟨v,h,_⟩)
    · exact le_rfl
    exact (l.not_ge h.2.2.pos).elim
  have cp := (isCompact_closedBall (read K x) d).of_isClosed_subset (okClosed hx m J d)
    (fun _ h => nearRead h)
  have c := (pTransfer (K:=K) (v:=id) (fun i => px i)).diff.continuous
  obtain ⟨v,hv,M⟩ := cp.exists_isMaxOn ⟨_,okRead hx m J l⟩
    ((c.sub (continuous_const (y:=rawT x))).abs.continuousOn)
  refine ⟨_,Or.inr ⟨v,hv,rfl⟩,?_⟩
  rintro y (⟨e,_⟩|⟨u,h,rfl⟩)
  · exact (e.not_ge l).elim
  exact M h

theorem attMono (hx : Initial K x) (m : ℕ) (J : Finset Key) :
    ∀ t t' y, t ≤ t' → Ach K m J x t y → Ach K m J x t' y := by
  intro t t' y le h
  rcases h with ⟨l,rfl⟩|⟨v,⟨i,m,s⟩,rfl⟩
  · by_cases n : t' < 0
    · exact Or.inl ⟨n,rfl⟩
    exact Or.inr ⟨_,okRead hx m J (le_of_not_gt n),by simp [retrieve hx.2.2]⟩
  exact Or.inr ⟨v,⟨i,m,s.mono le⟩,rfl⟩

theorem widthLaw (hx : Initial K x) (m : ℕ) (J : Finset Key) :
    ∃ w : ℝ → ℝ, (∀ t, IsGreatest {y | Ach K m J x t y} (w t)) ∧
    ((∀ᶠ t in small, w t = 0) ∨ ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧
       Rate w ((a:ℝ)/b) ∧ ∀ᶠ t in small, ∀ z ∈ Icc 0 (w t), Ach K m J x t z) := by
  choose w hw using attMax hx m J
  have A := attMono hx m J
  have mono : Monotone w := fun a b e => (hw b).2 (A _ _ _ e (hw a).1)
  have zero : w 0 = 0 := by
    rcases (hw 0).1 with ⟨_,e⟩|⟨v,h,e⟩
    · exact e
    have eq := dist_le_zero.mp (nearRead h)
    simpa [eq,retrieve hx.2.2] using e.symm
  have c := (pTransfer (K:=K) (v:=id) (fun i => px i)).diff (read K x)
  obtain ⟨D,p,L⟩ := c.isBigO_sub.exists_pos
  obtain ⟨R,r,E⟩ := Metric.mem_nhds_iff.mp L.bound
  refine ⟨w,hw,intervalLaw (attainedDef hx m J) hw mono A zero p ?_⟩
  filter_upwards [Ioo_mem_nhdsGT r] with t ht
  rcases (hw t).1 with ⟨l,_⟩|⟨v,h,e⟩
  · exact (ht.1.asymm l).elim
  have g := E (Metric.mem_ball.mpr (lt_of_le_of_lt (nearRead h) ht.2))
  rw [←e]
  have gh := g.trans (mul_le_mul_of_nonneg_left (show ‖v - read K x‖ ≤ t by rw [←dist_eq_norm];exact nearRead h) p.le)
  simpa only [id_eq,retrieve hx.2.2,Real.norm_eq_abs] using gh
end XR
end

-- Source module PricesX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {S : Set B} {U : B → Pair} {Y : B → Code.Path} {b : Code.Path}
  {a v h w c : ℝ} {center : B}
theorem distanceDown (hv : 0 < v) (hh : 0 < h) (hw : 0 < w) (hc : 0 < c)
    (ex : Expansion S Y U a v h b)
    (span : ∀ t ∈ Icc 0 (w/8), ∃ y ∈ S, |(U center).2-(U y).2|=c*t)
    {k : ℕ} (H : allows S Y h k) : 1+w/h ≤ toll a v c * k := by
  obtain ⟨D,G⟩ := H
  let e := gain a v*h/|c|
  have he : 0 < e := by unfold e gain; positivity
  have bk : Forecast.Book (Icc 0 (w/8)) (Forecast.ray (fun _ : Unit => (1:ℝ))) e k := by
    refine ⟨fun i _ => |(U center).2-(readout b a v h (D i h)).2|/c, fun t ht => ?_⟩
    obtain ⟨y,hy,eq⟩ := span t ht
    obtain ⟨i,hi⟩ := G y hy
    refine ⟨i,fun _ => ?_⟩
    have Hh : h ∈ Icc h (2*h) := ⟨le_rfl,by linarith⟩
    obtain ⟨l,r⟩ := (decode hv hh (ex y hy h Hh) (hi h Hh)).2
    let z := (readout b a v h (D i h)).2
    change |t*1 - |(U center).2-z|/c| ≤ _
    rw [mul_one,show t - |(U center).2-z|/c =
      (|(U center).2-(U y).2| - |(U center).2-z|)/c by rw [eq];field_simp,abs_div]
    refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans ?_) (abs_nonneg _)
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    unfold z
    exact abs_le.mpr ⟨by linarith, by linarith⟩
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

def inside (m : ℕ) (d : ℝ) : Set (Shell K J x) := {y | Sob m d (y.state-x)}
def admitsAt (K m : ℕ) (ν : ℝ) (J : Finset Key) (x : NS.Field) (d h : ℝ) (k : ℕ) :=
  ∃ book : Fin k → Code.Path, ∀ u : Trajectory, Initial K (u 0) →
      Sob m d (u 0 - x) → Match ↑J (u 0) x → Runs m ν (2*h) u →
      ∃ i, ∀ t ∈ Icc h (2*h), Code.close (outputEZ u t) (book i t) (h^3)
def jet (ν : ℝ) (y : Shell K J x) := Jet2 ν y.state
abbrev gainF := (((4:ℤ):ℝ)^2)
theorem priceModel (hv : 0 < ν) (hm : 12 ≤ m) (hx : Initial K x) (J : Finset Key) :
    ∃ (Y : Shell K J x → Code.Path) (b : Code.Path) (r : ℝ), 0 < r ∧
      ∀ d h : ℝ, 0 < d → d ≤ r → 0 < h → h ≤ r →
        Expansion (inside (K:=K) (x:=x) (J:=J) m d) Y (jet ν) gainF (2*ν) h b ∧
        ∀ k, admitsAt K m ν J x d h k ↔ allows (inside m d) Y h k := by
  obtain ⟨T,w,F,H,w0⟩ := shellSolve hv hm J hx
  obtain ⟨M,G⟩ := F.sobolev hm H
  let s := liftFlow univ 4 ν w
  let a := base J hx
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
  refine ⟨Target w,basePath 4 ν s a,min ρ (T/2),lt_min hp (half_pos F.time),?_⟩
  intro d h _ hd hh ht
  have cut : 2*h ≤ T := by linarith [ht.trans (min_le_right _ _ : min ρ (T/2) ≤ T/2)]
  refine ⟨fun y hy => E d h (hd.trans (min_le_left _ _)) hh (ht.trans (min_le_left _ _))
    y ⟨rfl,shellNear y hx hy⟩,fun k => ?_⟩
  constructor
  · rintro ⟨book,g⟩
    refine ⟨book,fun y hy => ?_⟩
    exact g (w y) (by rw [(w0 y).1];exact y.init) (by rw [(w0 y).1];exact hy)
      (by rw [(w0 y).1];exact y.agrees) ((w0 y).2.2.cut cut)
  rintro ⟨book,G⟩
  refine ⟨book,fun u i n g rn => ?_⟩
  let y : Shell K J x := ⟨u 0,i,g⟩
  obtain ⟨j,l⟩ := G y n
  have sol := (w0 y).2.2.cut cut
  have eq := PDEFlow.unique (by omega : 6 ≤ m) hv (by positivity : 0 ≤ 2*h) rn.2 sol.2
    rn.1 sol.1 (w0 y).1.symm
  refine ⟨j,fun t ht => ?_⟩
  have idy : outputEZ u t = Target w y t := by
    have agree := eq (show t ∈ Icc 0 (2*h) from ⟨hh.le.trans ht.1,ht.2⟩)
    unfold outputEZ
    rw [agree];rfl
  rw [idy]
  exact l t ht

theorem jetDelta (hm : 12 ≤ m) (ν : ℝ) (hx : Initial K x) (y : Shell K J x) :
    (jet ν y).1 = (jet ν (base J hx)).1 ∧
    (jet ν y).2 - (jet ν (base J hx)).2 = rawT y.state - rawT x := by
  obtain ⟨a,D⟩ := shellData J hx m
  have B (z : Shell K J x) : Bound a z.state := fun k =>
    (mul_le_mul_of_nonneg_left (wle (m:=m) (j:=3) (by omega) k) (norm_nonneg _)).trans
      ((D.sob z).le k)
  refine ⟨sameI y.agrees ν,?_⟩
  change (Jet2 ν y.state).2 - (Jet2 ν x).2 = _
  have by' := B y
  have bx : Bound a x := B (base J hx)
  rw [(corrected ν by' y.init.1 y.init.2.1).1,(corrected ν bx hx.1 hx.2.1).1,
    y.agrees.2.1,sameMom y.agrees.1]
  ring
end XR
end

-- Source module Classify
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

def ForecastRate (K m : ℕ) (ν : ℝ) (J : Finset Key) (x : NS.Field) (r : ℝ) :=
  ∃ l L ρ : ℝ, 0 < l ∧ 0 < L ∧ 0 < ρ ∧
  ∀ d h : ℝ, 0 < d → d ≤ ρ → 0 < h → h ≤ ρ →
    ∃ k : ℕ, IsLeast {k | admitsAt K m ν J x d h k} k ∧
      l*(1+d^r/h) ≤ k ∧ (k:ℝ) ≤ L*(1+d^r/h)
def ExactOne (K m : ℕ) (ν : ℝ) (J : Finset Key) (x : NS.Field) :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ d h : ℝ, 0 < d → d ≤ ρ → 0 < h → h ≤ ρ →
    IsLeast {k | admitsAt K m ν J x d h k} 1

theorem reached (y : Shell K J x) {d : ℝ} (e : y ∈ inside m d) :
    Ach K m J x d |rawT y.state-rawT x| := by
  refine Or.inr ⟨read K y.state,?_⟩
  unfold ok
  rw [retrieve y.init.2.2]
  exact ⟨⟨y.init,y.agrees,e⟩,rfl⟩
theorem centerIn (hx : Initial K x) (m : ℕ) (J : Finset Key) {d : ℝ} (e : 0 < d) :
    base J hx ∈ inside m d := by
  have t := (okRead hx m J e.le).2.2
  rw [retrieve hx.2.2] at t
  exact t

theorem jetOne (hv : 0 < ν) (hm : 12 ≤ m) (hx : Initial K x) {r : ℝ} (hr : 0 < r)
    (fix : ∀ y : Shell K J x, y ∈ inside m r → rawT y.state = rawT x) :
    ExactOne K m ν J x := by
  obtain ⟨Y,b,s,p,H⟩ := priceModel hv hm hx J
  refine ⟨min r s,lt_min hr p,fun d h hd ld hh lh => ?_⟩
  obtain ⟨E,M⟩ := H d h hd (ld.trans (min_le_right _ _)) hh (lh.trans (min_le_right _ _))
  simp only [M]
  apply one hh E (centerIn hx m J hd)
  intro y hy
  obtain ⟨a,c⟩ := jetDelta hm ν hx y
  have eq := fix y (Size.mono (show Sob m d (y.state-x) from hy) (ld.trans (min_le_left _ _)))
  exact Prod.ext a (sub_eq_zero.mp (c.trans (sub_eq_zero.mpr eq)))

theorem higherRates (hv : 0 < ν) (hm : 12 ≤ m) (hx : Initial K x) (J : Finset Key) :
    ExactOne K m ν J x ∨
    ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧ ForecastRate K m ν J x ((a:ℝ)/b) := by
  obtain ⟨w,mx,z|⟨a,b,hb,ab,⟨l,L,hl,hL,R⟩,I⟩⟩ := widthLaw hx m J
  · left
    obtain ⟨d,p,e⟩ := ((show ∀ᶠ t in small, 0<t from self_mem_nhdsWithin).and z).exists
    refine jetOne hv hm hx p fun y hy => ?_
    have u := (mx d).2 (reached y hy)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (u.trans e.le))
  obtain ⟨Y,q,s,p,H⟩ := priceModel hv hm hx J
  obtain ⟨t,t0,B⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (R.and I)
  let r := (a:ℝ)/b
  let c := toll gainF (2*ν) l
  have hc : 0 < c := by unfold c toll gain; positivity
  right
  refine ⟨a,b,hb,ab,1/c,Three.overhead L gainF (2*ν),min t s,
    by positivity,?_,lt_min t0 p,?_⟩
  · unfold Three.overhead gainF
    positivity
  intro d h hd ld hh lh
  obtain ⟨E,M⟩ := H d h hd (ld.trans (min_le_right _ _)) hh (lh.trans (min_le_right _ _))
  obtain ⟨⟨low,up⟩,span⟩ := B (show d ∈ Ioc 0 t from ⟨hd,ld.trans (min_le_left _ _)⟩)
  have pd : 0 < d^r := by positivity
  have A (y : Shell K J x) (hy : y ∈ inside m d) :
      (jet ν y).1 = (jet ν (base J hx)).1 ∧
      |(jet ν y).2-(jet ν (base J hx)).2| ≤ L*d^r := by
    obtain ⟨i,g⟩ := jetDelta hm ν hx y
    refine ⟨i,?_⟩
    rw [g]
    exact ((mx d).2 (reached y hy)).trans up
  obtain ⟨k,ku,cover⟩ := oneUp hh pd hL E A
  have someBook : ∃ k, admitsAt K m ν J x d h k := ⟨k,(M k).mpr cover⟩
  refine ⟨Nat.find someBook,⟨Nat.find_spec someBook,fun _ e => Nat.find_min' someBook e⟩,?_,
    (Nat.cast_le.mpr (Nat.find_min' someBook ((M k).mpr cover))).trans ku⟩
  rw [one_div,inv_mul_le_iff₀ hc]
  apply distanceDown (center:=base J hx) (by positivity) hh pd hl E _ ((M _).mp (Nat.find_spec someBook))
  intro u hu
  have le : l*u ≤ w d := le_trans (mul_le_mul_of_nonneg_left
    (show u ≤ d^r by linarith [hu.2]) hl.le) low
  obtain (⟨e,_⟩|⟨v,hv',e⟩) := span (l*u) ⟨mul_nonneg hl.le hu.1,le⟩
  · exact (e.asymm hd).elim
  let y : Shell K J x := ⟨wire v,hv'.1,hv'.2.1⟩
  refine ⟨y,hv'.2.2,?_⟩
  rw [abs_sub_comm,(jetDelta hm ν hx y).2]
  exact e
end XR
end

-- Source module SelectX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

def half (K : ℕ) : Finset Wave :=
  ((Finset.Icc (1:ℤ) K) ×ˢ Finset.Icc (-(K:ℤ)) K) ∪
  (({0} : Finset ℤ) ×ˢ Finset.Icc (1:ℤ) K)
def count (K : ℕ) := 2*K*(K+1)
def cost (K : ℕ) := if K ≤ 1 then 0 else if K < 4 then count K - 2 else count K - 3
theorem halfSize (K : ℕ) : (half K).card = count K := by
  have dis : Disjoint ((Finset.Icc (1:ℤ) K) ×ˢ Finset.Icc (-(K:ℤ)) K)
      (({0} : Finset ℤ) ×ˢ Finset.Icc (1:ℤ) K) := by
    apply Finset.disjoint_left.mpr
    simp [Finset.mem_product,Finset.mem_Icc]

  rw [half,Finset.card_union_of_disjoint dis]
  simp only [Finset.card_product,Int.card_Icc,Finset.card_singleton]
  rw [show ((K:ℤ)+1-1).toNat = K by omega,show ((K:ℤ)+1 - -K).toNat=2*K+1 by omega]
  unfold count;ring
def has (S : Finset Wave) (p : Wave) := p ∈ S ∨ -p ∈ S
def Keys (S : Finset Wave) : Set Key := {a | has S a.1 ∧ has S a.2 ∧ has S (a.1+a.2)}
abbrev V (S : Finset Wave) := ↥S → ℝ
def get (S : Finset Wave) (p : Wave) : V S →ₗ[ℝ] ℝ :=
  if h : p ∈ S then LinearMap.proj ⟨p,h⟩
  else if h : -p ∈ S then -LinearMap.proj ⟨-p,h⟩ else 0
def row (S : Finset Wave) (a : Key) := get S a.1 + get S a.2 - get S (a.1+a.2)
variable {S : Finset Wave} {p q : Wave}
theorem atPos (hp : p ∈ S) (v : V S) : get S p v = v ⟨p,hp⟩ := by simp [get,hp]
theorem opp (s : S ⊆ half K) (hp : p ∈ S) : -p ∉ S := by
  intro h
  have a := s hp
  have b := s h
  simp only [half,Finset.mem_union,Finset.mem_product,Finset.mem_Icc,Finset.mem_singleton,Prod.fst_neg,Prod.snd_neg] at a b
  omega
theorem getNeg (s : S ⊆ half K) (v : V S) (hp : has S p) : get S (-p) v = -get S p v := by
  rcases hp with h|h
  · simp [get,h,opp s h]
  · have a := opp s h
    rw [neg_neg] at a
    simp [get,h,a]
theorem pick (S : Finset Wave) (U : Submodule ℝ (V S)) (n : ℕ) (b : Module.finrank ℝ U ≤ n) :
    ∃ J : Finset Key, (↑J : Set Key) ⊆ Keys S ∧ J.card ≤ n ∧
    ∀ v ∈ U, (∀ a ∈ J, row S a v = 0) → ∀ a ∈ Keys S, row S a v = 0 := by
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases ok : ∀ v ∈ U, ∀ a ∈ Keys S, row S a v = 0
    · exact ⟨∅,by simp,by simp,fun v hv _ => ok v hv⟩
    push Not at ok
    obtain ⟨v,hv,a,ha,e⟩ := ok
    let W := U ⊓ LinearMap.ker (row S a)
    have lt : W < U := lt_of_le_not_ge inf_le_left (fun h => e (h hv).2)
    have l := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt lt) b
    obtain ⟨J,g,c,t⟩ := ih _ l W le_rfl
    refine ⟨insert a J,?_,(Finset.card_insert_le _ _).trans (by omega),?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact ha
      · exact g h
    · intro u hu hu'
      exact t u ⟨hu,hu' a (Finset.mem_insert_self _ _)⟩ fun i hi => hu' i (Finset.mem_insert_of_mem hi)
def tilt (A B : ℝ) (p : Wave) : ℝ := A*p.1+B*p.2
theorem tiltAdd (A B : ℝ) (p q : Wave) : tilt A B (p+q) = tilt A B p + tilt A B q := by
  simp [tilt]; ring
theorem tiltNeg (A B : ℝ) (p : Wave) : tilt A B (-p) = -tilt A B p := by simp [tilt];ring
theorem select (s : S ⊆ half K) (hp : p ∈ S) (hq : q ∈ S) (ne : det p q ≠ 0) :
    ∃ J : Finset Key, (↑J : Set Key) ⊆ Keys S ∧ J.card ≤ S.card-2 ∧
    ∀ v : V S, (∀ a ∈ J, row S a v = 0) → ∀ a ∈ Keys S, row S a v = 0 := by
  let L := LinearMap.ker (get S p)
  let W := L ⊓ LinearMap.ker (get S q)
  have diff : p ≠ q := by rintro rfl; apply ne; simp [det,mul_comm]
  have lt : W < L := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    let v : V S := fun u => if u.val=q then 1 else 0
    have e : v ∈ L := by change get S p v=0;rw [atPos hp];simp [v,diff]
    have z : get S q v=0 := (h e).2
    rw [atPos hq] at z
    simp [v] at z
  have lt' : L < ⊤ := by
    apply lt_of_le_not_ge le_top
    intro h
    have z : get S p (fun _ => 1)=0 := h Submodule.mem_top
    rw [atPos hp] at z
    norm_num at z
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_lt_finrank_of_lt lt'
  rw [finrank_top,Module.finrank_pi,Fintype.card_coe] at b
  obtain ⟨J,g,c,t⟩ := pick S W (S.card-2) (by omega)
  refine ⟨J,g,c,fun v hv => ?_⟩
  let A := (p.2 * get S q v - q.2 * get S p v) / det p q
  let B := (q.1 * get S p v - p.1 * get S q v) / det p q
  let u : V S := fun i => v i - tilt A B i.val
  have e (i : Wave) (h : has S i) : get S i u = get S i v - tilt A B i := by
    rcases h with j|j
    · rw [atPos j,atPos j]
    · have f := getNeg s u (p:=i) (.inr j)
      have d := getNeg s v (p:=i) (.inr j)
      rw [atPos j] at f d
      change v ⟨-i,j⟩ - tilt A B (-i) = _ at f
      rw [tiltNeg] at f
      linarith
  have w : u ∈ W := by
    change get S p u = 0 ∧ get S q u = 0
    rw [e p (.inl hp),e q (.inl hq)]
    unfold A B tilt
    constructor <;> field_simp <;> unfold det <;> ring
  have r (i : Key) (h : i ∈ Keys S) : row S i u = row S i v := by
    simp only [row,LinearMap.sub_apply,LinearMap.add_apply,e _ h.1,e _ h.2.1,e _ h.2.2,tiltAdd]
    ring
  intro i hi
  rw [← r i hi]
  exact t u w (fun z hz => (r z (g hz)).trans (hv z hz)) i hi
end XP
end

-- Source module LockX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {S : Finset Wave} {p q : Wave}
def turnP (t : ℝ) := Complex.exp (t*Complex.I)
@[simp] theorem turn0 : turnP 0 = 1 := by simp [turnP]
theorem turnAdd (a b : ℝ) : turnP (a+b) = turnP a * turnP b := by
  simp [turnP,add_mul,Complex.exp_add]
theorem turnNeg (a : ℝ) : turnP (-a) = conj (turnP a) := by
  simp [turnP,← Complex.exp_conj]
theorem lock {z : ℂ} (nz : z ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), (turnP t*z).re = z.re → t = 0 := by
  have c : Continuous (fun t => (turnP t*z).im) := by unfold turnP;fun_prop
  have near : ∀ᶠ t in 𝓝 (0:ℝ), (turnP t*z).im = -z.im → (turnP t*z).im=z.im := by
    by_cases h : -z.im = z.im
    · exact Eventually.of_forall fun _ e => e.trans h
    · have h' : (turnP 0*z).im ≠ -z.im := by simpa using Ne.symm h
      filter_upwards [c.continuousAt.eventually (isOpen_ne.mem_nhds h')] with t ht ht'
      exact (ht ht').elim
  have g : (0:ℝ) ∈ Ioo (-Real.pi) (-Real.pi+2*Real.pi) := by
    constructor <;> linarith [Real.pi_pos]
  filter_upwards [near,isOpen_Ioo.mem_nhds g] with t ht hi h
  have n : ‖turnP t*z‖=‖z‖ := by rw [norm_mul,turnP,Complex.norm_exp_ofReal_mul_I,one_mul]
  have e := congrArg (fun x : ℝ => x^2) n

  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,h] at e
  have f : (turnP t*z).im = z.im ∨ (turnP t*z).im = -z.im := by
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith)
  have he : turnP t * z = z := Complex.ext h (f.elim id ht)
  have a : turnP t = 1 := mul_right_cancel₀ nz (he.trans (one_mul _).symm)
  have b := Complex.arg_exp_mul_I t
  rw [← turnP,a,Complex.arg_one,(toIocMod_eq_self _).mpr ⟨hi.1,hi.2.le⟩] at b
  exact b.symm

def liftP (y : Shell K J x) (S : Finset Wave) : V S := fun i =>
  Complex.arg (y.state i.val / x i.val)
theorem rotated (y : Shell K J x) (h : Initial K x) (s : S ⊆ half K) (hp : has S p) :
    y.state p = turnP (get S p (liftP y S)) * x p := by
  have core (q : Wave) (hq : q ∈ S) : y.state q = turnP (get S q (liftP y S)) * x q := by
    rw [atPos hq]
    by_cases z : x q = 0
    · have t := y.agrees.1 q
      rw [z,norm_zero,norm_eq_zero] at t
      simp [z,t]
    have w := Complex.norm_mul_exp_arg_mul_I (y.state q / x q)
    rw [norm_div,y.agrees.1,div_self (norm_ne_zero_iff.mpr z),Complex.ofReal_one,one_mul] at w
    exact (div_eq_iff z).mp w.symm
  rcases hp with a|a
  · exact core _ a
  · have t := core _ a
    rw [getNeg s _ (.inr a),turnNeg,y.init.1 p,h.1 p,← map_mul] at t
    exact (starRingEnd ℂ).injective t
theorem move (h : Initial K x) (s : S ⊆ half K)
    (nz : ∀ p ∈ S, x p ≠ 0) (hp : has S p) :
    Tendsto (fun y : Shell K J x => get S p (liftP y S)) (𝓝 (base J h)) (𝓝 0) := by
  have core (q : Wave) (hq : q ∈ S) : Tendsto (fun y : Shell K J x => get S q (liftP y S))
      (𝓝 (base J h)) (𝓝 0) := by
    simp only [atPos hq,liftP]
    have t : Tendsto (fun y : Shell K J x => y.state q / x q) (𝓝 (base J h)) (𝓝 1) := by
      have a := ((shellCont (K:=K) (J:=J) (x:=x) q).div_const (x q)).tendsto (base J h)
      simpa only [base,div_self (nz q hq)] using a
    simpa [Function.comp_def] using (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp t
  rcases hp with a|a
  · exact core p a
  · simpa only [getNeg s _ (p:=p) (.inr a),neg_neg,neg_zero] using (core _ a).neg
theorem hasNeg (h : has S p) : has S (-p) := by simpa [has,or_comm] using h
theorem nonzero (h : Initial K x) (nz : ∀ p ∈ S, x p ≠ 0) (hp : has S p) : x p ≠ 0 := by
  rcases hp with a|a
  · exact nz _ a
  · intro e; exact nz _ a (by rw [h.1 p,e,map_zero])
theorem charEq (h : Initial K x) (s : S ⊆ half K) (y : Shell K J x) {a : Key} (ha : a ∈ Keys S) :
    prod y.state a = (turnP (row S a (liftP y S))*(x a.1*x a.2*x (-(a.1+a.2)))).re := by
  rw [Link.prod,rotated y h s ha.1,rotated y h s ha.2.1,rotated y h s (hasNeg ha.2.2),getNeg s _ ha.2.2]
  simp only [row,LinearMap.sub_apply,LinearMap.add_apply]
  rw [sub_eq_add_neg,turnAdd,turnAdd]
  congr 1;ring
theorem lockRows (h : Initial K x) (s : S ⊆ half K) (nz : ∀ p ∈ S, x p ≠ 0)
    (g : (↑J : Set Key) ⊆ Keys S) :
    ∀ᶠ y in 𝓝 (base J h), ∀ a ∈ J, row S a (liftP y S)=0 := by
  apply (eventually_all_finite J.finite_toSet).mpr
  intro a ha
  have t := g ha
  have u : Tendsto (fun y : Shell K J x => row S a (liftP y S)) (𝓝 (base J h)) (𝓝 0) := by
    simpa only [row,LinearMap.add_apply,LinearMap.sub_apply,add_zero,sub_zero] using
      ((move (J:=J) h s nz t.1).add (move h s nz t.2.1)).sub (move h s nz t.2.2)
  have z := mul_ne_zero (mul_ne_zero (nonzero h nz t.1) (nonzero h nz t.2.1))
    (nonzero h nz (hasNeg t.2.2))
  filter_upwards [u.eventually (lock z)] with y hy
  exact hy ((charEq h s y t).symm.trans (y.agrees.2.2.2 _ ha))
end XP
end

-- Source module AxesX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

def tip (K : ℕ) : Wave := (K,K)
def cut (K : ℕ) := (half K).erase (tip K)
theorem cutSub (K : ℕ) : cut K ⊆ half K := Finset.erase_subset _ _
theorem coords {p : Wave} : p ∈ half K ↔
    (1 ≤ p.1 ∧ p.1 ≤ K ∧ -(K:ℤ) ≤ p.2 ∧ p.2 ≤ K) ∨ (p.1=0 ∧ 1 ≤ p.2 ∧ p.2 ≤ K) := by
  simp only [half,Finset.mem_union,Finset.mem_product,Finset.mem_Icc,Finset.mem_singleton,and_assoc]
theorem cutMem {p : Wave} : has (cut K) p ↔ p ∈ band K ∧ p ≠ 0 ∧ p ≠ tip K ∧ p ≠ -tip K := by
  simp only [has,cut,Finset.mem_erase,coords,band,mem_ofPred_eq,ne_eq,Prod.ext_iff,
    Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,tip];omega
theorem allMem {p : Wave} : has (half K) p ↔ p ∈ band K ∧ p ≠ 0 := by
  simp only [has,coords,band,mem_ofPred_eq,ne_eq,Prod.ext_iff,
    Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero];omega
def angle {S : Finset Wave} (v : V S) (p : Wave) := get S p v
theorem axes (hk : 4 ≤ K) {v : V (cut K)}
    (z : ∀ a ∈ Keys (cut K), row (cut K) a v=0) {p : Wave} (hp : has (cut K) p) :
    angle v p = tilt (angle v (1,0)) (angle v (0,1)) p := by
  let L := tilt (angle v (1,0)) (angle v (0,1))
  have plus (a b : Wave) (ha : has (cut K) a) (hb : has (cut K) b) (hc : has (cut K) (a+b))
      (x : angle v a=L a) (y : angle v b=L b) : angle v (a+b)=L (a+b) := by
    have e : angle v a + angle v b - angle v (a+b) = 0 := z (a,b) ⟨ha,hb,hc⟩
    rw [x,y] at e
    unfold L at *
    rw [tiltAdd];exact (sub_eq_zero.mp e).symm
  have axis (a : Wave) (ha : a=(1,0) ∨ a=(0,1)) (n : ℕ) (hn : 1 ≤ n) (le : n ≤ K) :
      angle v (n • a)=L (n • a) := by
    have valid (j : ℕ) (hj : 1 ≤ j) (lj : j ≤ K) : has (cut K) (j • a) := by
      rcases ha with rfl|rfl <;> simp [cutMem,band,tip,Prod.ext_iff] <;> omega
    induction n, hn using Nat.le_induction with
    | base => rcases ha with rfl|rfl <;> simp [L,tilt]
    | succ i hi ih =>
      have e := valid (i+1) (by omega) le
      rw [succ_nsmul] at e ⊢
      exact plus _ _ (valid i hi (by omega)) (by simpa using valid 1 le_rfl (by omega))
        e (ih (by omega)) (by rcases ha with rfl|rfl <;> simp [L,tilt])
  have hor (i : ℤ) (hi : 1 ≤ i) (li : i ≤ K) : angle v (i,0)=L (i,0) := by
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using
      axis (1,0) (.inl rfl) i.toNat (by omega) (by omega)
  have ver (i : ℤ) (hi : 1 ≤ i) (li : i ≤ K) : angle v (0,i)=L (0,i) := by
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using
      axis (0,1) (.inr rfl) i.toNat (by omega) (by omega)
  have neg (a : Wave) (h : has (cut K) a) (e : angle v a=L a) : angle v (-a)=L (-a) := by
    unfold L at e ⊢;rw [tiltNeg,← show angle v a = _ from e];exact getNeg (cutSub K) v h
  have core (a : Wave) (h : a ∈ cut K) : angle v a=L a := by
    have t : has (cut K) a := .inl h
    obtain ⟨i,j⟩ := a
    have g := coords.mp (cutSub K h)
    change (1 ≤ i ∧ i ≤ K ∧ -(K:ℤ) ≤ j ∧ j ≤ K) ∨ (i=0 ∧ 1 ≤ j ∧ j ≤ K) at g
    by_cases b : i = 0
    · subst i;exact ver j (by omega) (by omega)
    by_cases d : j = 0
    · subst j;exact hor i (by omega) (by omega)
    have h1 : has (cut K) (i,0) := by simp [cutMem,band,tip,Prod.ext_iff];omega
    have h2 : has (cut K) (0,j) := by simp [cutMem,band,tip,Prod.ext_iff];omega
    have h3 : angle v (0,j)=L (0,j) := by
      by_cases y : 1 ≤ j
      · exact ver j y (by omega)
      simpa using neg _ (hasNeg h2) (by simpa using ver (-j) (by omega) (by omega))
    simpa using plus _ _ h1 h2 (by simpa using t) (hor i (by omega) (by omega)) h3
  rcases hp with a|a
  · exact core p a
  · simpa using neg _ (.inl a) (core _ a)
end XP
end

-- Source module CornerX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem dec0 (h : Initial K x) : decay x := by
  obtain ⟨a,t⟩ := h.sob 12
  have b : Bound a x := fun k =>
    (mul_le_mul_of_nonneg_left (wle (m:=12) (j:=3) (by omega) k) (norm_nonneg _)).trans (t.le k)
  exact b.dec
theorem pin {D : Type} [TopologicalSpace D] (a : D) (f : D → ℂ) (c : Continuous f)
    (n : ∀ b, ‖f b‖=‖f a‖) : ∀ᶠ b in 𝓝 a, (f b).re=(f a).re → f b=f a := by
  have t : ∀ᶠ b in 𝓝 a, (f b).im = -(f a).im → (f b).im=(f a).im := by
    by_cases h : -(f a).im = (f a).im
    · exact Eventually.of_forall fun _ e => e.trans h
    · filter_upwards [(Complex.continuous_im.comp c).continuousAt.eventually (isOpen_ne.mem_nhds (Ne.symm h))]
        with b hb hb'
      exact (hb hb').elim
  filter_upwards [t] with b hb h
  have e : ‖f b‖^2=‖f a‖^2 := congrArg (·^2) (n b)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,h] at e
  have d : (f b).im=(f a).im ∨ (f b).im= -(f a).im := sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith)
  exact Complex.ext h (d.elim id hb)
theorem tipIn (hk : 4 ≤ K) : tip K ∈ half K := by simp [coords,tip];omega
theorem lowerIn (hk : 4 ≤ K) : below (tip K) ∈ cut K := by
  simp [cut,coords,below,tip,Prod.ext_iff];omega
theorem tipReal (hk : 4 ≤ K) (h : Initial K x) (y : Shell K J x) (A : ℝ)
    (away : ∀ p, has (cut K) p → y.state p = turnP (A*p.1)*x p) :
    (ratio y.state (tip K)).re=(ratio x (tip K)).re := by
  have hv : Anchor.valid (tip K) := by simp [Anchor.valid,tip];omega
  have d : (adv y.state F4).re - (adv x F4).re =
      injEdge (tip K)*((ratio y.state (tip K)).re-(ratio x (tip K)).re) := by
    rw [← Complex.sub_re,adv,adv,← (termSum (dec0 y.init) F4).tsum_sub (termSum (dec0 h) F4),
      tsum_eq_sum (s:=pairE (tip K)) _,Finset.sum_sub_distrib,Complex.sub_re,
      totalI hv y.init.1,totalI hv h.1,mul_sub]
    intro p hp
    apply sub_eq_zero.mpr
    unfold term
    have e : y.state p*y.state (F4-p)=x p*x (F4-p) := by
      by_cases a : p ∈ band K
      · by_cases b : F4-p ∈ band K
        · by_cases z : p=0
          · rw [z,y.init.2.1,h.2.1,zero_mul,zero_mul]
          by_cases z' : F4-p=0
          · rw [z',y.init.2.1,h.2.1,mul_zero,mul_zero]
          have j : has (cut K) p ∧ has (cut K) (F4-p) := by
            simp only [cutMem,band,mem_ofPred_eq,pairE,Finset.mem_insert,Finset.mem_singleton,
              Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,F4,force,tip,below,
              ne_eq,Prod.fst_zero,Prod.snd_zero] at *
            omega
          rw [away _ j.1,away _ j.2,mul_mul_mul_comm,← turnAdd,
            show A*p.1+A*(F4-p).1=0 by simp [F4,force],turn0,one_mul]
        · rw [y.init.2.2 _ b,h.2.2 _ b,mul_zero,mul_zero]
      · rw [y.init.2.2 _ a,h.2.2 _ a,zero_mul,zero_mul]
    rw [e]
  rw [show (adv y.state F4).re=(adv x F4).re from y.agrees.2.2.1,sub_self] at d
  exact sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left (edgeWeights hv).1)
theorem tipComplete (hk : 4 ≤ K) (h : Initial K x) (nz : ∀ p ∈ half K, x p ≠ 0) (J : Finset Key) :
    ∀ᶠ y in 𝓝 (base J h), (∀ a ∈ Keys (cut K), row (cut K) a (liftP y (cut K))=0) →
      ∃ A : ℝ, ∀ p, y.state p = turnP (A*p.1)*x p := by
  let c := tip K
  have f : has (cut K) F4 := by simp [cutMem,band,F4,force,Prod.ext_iff,tip];omega
  have f0 := nonzero h nz (p:=F4) (by apply allMem.mpr;exact ⟨(cutMem.mp f).1,(cutMem.mp f).2.1⟩)
  have l := move (J:=J) h (cutSub K) (fun p t => nz p (cutSub K t)) f
  have r := pin (base J h) (fun y => ratio y.state c)
    ((shellCont c).mul (continuous_star.comp (shellCont (below c))))
    (by intro y; simp only [ratio,norm_mul,Complex.norm_conj,y.agrees.1,base])
  filter_upwards [l.eventually (lock f0),r] with y hy hr z
  let v := liftP y (cut K)
  let A := angle v (1,0)
  have Z : angle v F4 = 0 := hy (by rw [← rotated y h (cutSub K) f];exact y.agrees.2.1)
  have b : angle v (0,1)=0 := by
    rw [axes hk z f] at Z
    simp [tilt,F4,force] at Z
    simpa [v] using Z
  have away (p : Wave) (hp : has (cut K) p) : y.state p = turnP (A*p.1)*x p := by
    rw [rotated y h (cutSub K) hp,show get (cut K) p v = _ from axes hk z hp]
    simp [tilt,b,A,v] at *
  have eq : ratio y.state c = ratio x c := hr (tipReal hk h y A away)
  have ec : y.state c = turnP (A*c.1)*x c := by
    apply mul_right_cancel₀ (show conj (y.state (below c)) ≠ 0 by
      simp only [map_ne_zero];intro g
      have u := y.agrees.1 (below c)
      rw [g,norm_zero,eq_comm,norm_eq_zero] at u
      exact nz _ (cutSub K (lowerIn hk)) u)
    change ratio y.state c = _
    rw [eq,away _ (.inl (lowerIn hk)),map_mul,← turnNeg,mul_mul_mul_comm,← turnAdd]
    change ratio x c = turnP (A*c.1+ -(A*c.1))*_
    rw [add_neg_cancel,turn0,one_mul];rfl
  refine ⟨A,fun p => ?_⟩
  by_cases a : p ∈ band K
  · by_cases t : p=0
    · simp [t,h.2.1,y.init.2.1]
    by_cases t' : p=c
    · exact t' ▸ ec
    by_cases d : p= -c
    · rw [d,y.init.1 c,h.1 c,ec,map_mul,← turnNeg,Prod.fst_neg,Int.cast_neg,mul_neg]
    exact away p (cutMem.mpr ⟨a,t,t',d⟩)
  · rw [y.init.2.2 _ a,h.2.2 _ a,mul_zero]
end XP
end

-- Source module SupportX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {S : Finset Wave}
def Occupies (S : Finset Wave) (x : NS.Field) := ∀ p, has S p ↔ x p ≠ 0
theorem recover (h : Initial K x) (occ : Occupies S x) (y : Shell K J x)
    (all : ∀ a ∈ Keys S, Link.prod y.state a = Link.prod x a) :
    rawT y.state=rawT x := by
  have hits : Hits {p | has S p} (Keys S) := by
    intro p hp q hq r hr g
    have e : -(p+q)=r := g.sums.1
    rw [← e] at hr
    exact ⟨(p,q),⟨hp,hq,by simpa using hasNeg (show has S (-(p+q)) from hr)⟩,by simp [orbit]⟩
  apply sufficient hits ⟨y.agrees.1,y.agrees.2.1,y.agrees.2.2.1,all⟩ y.init.1 h.1 (dec0 y.init) (dec0 h)
  intro k hk
  exact norm_eq_zero.mp (by rw [y.agrees.1,not_not.mp (mt (occ k).mpr hk),norm_zero])
theorem exactNear (hv : 0 < ν) (hm : 12 ≤ m) (h : Initial K x)
    (fixed : ∀ᶠ y in 𝓝 (base J h), rawT y.state=rawT x) : XR.ExactOne K m ν J x := by
  obtain ⟨d,p,s⟩ := Metric.mem_nhds_iff.mp fixed
  exact XR.jetOne hv hm h (show 0<d/2 by positivity) fun y hy =>
    s (Metric.mem_ball.mpr ((shellNear y h hy).trans_lt (by linarith)))
theorem basic (hv : 0 < ν) (hm : 12 ≤ m) (s : S ⊆ half K) (hp : ∃ p ∈ S, ∃ q ∈ S, det p q ≠ 0) :
    ∃ J : Finset Key, J.card ≤ S.card-2 ∧
      ∀ x, Initial K x → Occupies S x → XR.ExactOne K m ν J x := by
  obtain ⟨p,hp,q,hq,d⟩ := hp
  obtain ⟨J,g,b,f⟩ := select s hp hq d
  refine ⟨J,b,fun x h o => exactNear hv hm h ?_⟩
  filter_upwards [lockRows h s (fun i a => (o i).mp (.inl a)) g] with y hy
  apply recover h o y
  intro a ha
  rw [charEq h s y ha,f _ hy a ha,turn0,one_mul];rfl
theorem freeTip (hv : 0 < ν) (hm : 12 ≤ m) (hk : 4 ≤ K) :
    ∃ J : Finset Key, J.card ≤ count K-3 ∧
      ∀ x, Initial K x → Occupies (half K) x → XR.ExactOne K m ν J x := by
  have p : (1,0) ∈ cut K := by simp [cut,coords,tip,Prod.ext_iff];omega
  have q : (0,1) ∈ cut K := by simp [cut,coords,tip,Prod.ext_iff];omega
  obtain ⟨J,g,b,f⟩ := select (cutSub K) p q (by norm_num [det])
  rw [cut,Finset.card_erase_of_mem (tipIn hk),halfSize,Nat.sub_sub] at b
  refine ⟨J,b,fun x h o => exactNear hv hm h ?_⟩
  have n (i) (a : i ∈ half K) := (o i).mp (.inl a)
  filter_upwards [lockRows h (cutSub K) (fun i a => n i (cutSub K a)) g, tipComplete hk h n J] with y hy t
  obtain ⟨A,H⟩ := t (f _ hy)
  apply recover h o y
  intro a _
  rw [Link.prod,Link.prod,H,H a.2,H (-(a.1+a.2)),mul_mul_mul_comm _ (x a.1) _ (x a.2),mul_mul_mul_comm
    (turnP _ * _ ) (x a.1*x a.2),← turnAdd,← turnAdd,
    show A*a.1.1 + A*a.2.1 + A*(-(a.1+a.2)).1 = 0 by simp;ring,turn0,one_mul]
theorem tiny (hk : K ≤ 1) {p : Wave} (hp : p ∈ half K) : energy p = 1 ∨ energy p = 2 := by
  obtain ⟨i,j⟩ := p
  have t := coords.mp hp
  simp only at t
  have a : 0 ≤ i := by omega
  have b : i ≤ 1 := by omega
  have d : -1 ≤ j := by omega
  have e : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> norm_num [energy];omega
theorem supportUpper (hv : 0 < ν) (hm : 12 ≤ m) (s : S ⊆ half K) :
    ∃ J : Finset Key, J.card ≤ cost K ∧
      ∀ x, Initial K x → Occupies S x → XR.ExactOne K m ν J x := by
  by_cases a : ∃ p, has S p ∧ ∃ q, has S q ∧ ∃ r, has S r ∧ Active p q r
  · obtain ⟨p,hp,q,hq,r,hr,g⟩ := a
    have big : ¬K ≤ 1 := by
      intro hk
      have u (v) (l : has S v) : energy v = 1 ∨ energy v = 2 := by
        rcases l with h|h
        · exact tiny hk (s h)
        simpa only [eneg] using tiny hk (s h)
      have := u p hp
      have := u q hq
      have := u r hr
      grind [Active]
    have two : ∃ i ∈ S, ∃ j ∈ S, det i j ≠ 0 := by
      have d := g.nz
      rcases hp with t|t <;> rcases hq with w|w
      all_goals refine ⟨_,t,_,w,?_⟩;simp [det] at d ⊢;intro e;apply d;linarith
    simp only [cost,big,↓reduceIte]
    by_cases small : K < 4
    · simp only [small,↓reduceIte]
      obtain ⟨J,b,t⟩ := basic hv hm s two
      exact ⟨J,b.trans (Nat.sub_le_sub_right ((Finset.card_le_card s).trans_eq (halfSize K)) _),t⟩
    simp only [small,↓reduceIte]
    by_cases f : S = half K
    · subst S;exact freeTip hv hm (by omega)
    have l := Finset.card_lt_card (show S ⊂ half K from ⟨s,fun v => f (Finset.Subset.antisymm s v)⟩)
    rw [halfSize] at l
    obtain ⟨J,b,t⟩ := basic hv hm s two
    exact ⟨J,by omega,t⟩
  refine ⟨∅,by simp,fun x h o => exactNear hv hm h (Eventually.of_forall fun y => ?_)⟩
  have hits : Hits {p | has S p} (↑(∅ : Finset Key)) :=
    fun p hp q hq r hr g => (a ⟨p,hp,q,hq,r,hr,g⟩).elim
  apply sufficient hits y.agrees y.init.1 h.1 (dec0 y.init) (dec0 h)
  intro k hk
  exact norm_eq_zero.mp (by rw [y.agrees.1,not_not.mp (mt (o k).mpr hk),norm_zero])
theorem supportExists (h : Initial K x) : ∃ S, S ⊆ half K ∧ Occupies S x := by
  refine ⟨(half K).filter (fun i => x i ≠ 0),Finset.filter_subset _ _,fun p => ?_⟩
  simp only [has,Finset.mem_filter,h.1 p,map_ne_zero]
  constructor
  · rintro (a|a) <;> exact a.2
  intro e
  have t : has (half K) p := allMem.mpr ⟨by by_contra v;exact e (h.2.2 p v),by rintro rfl;exact e h.2.1⟩
  exact t.imp (fun a => ⟨a,e⟩) (fun a => ⟨a,e⟩)
end XP
end

-- Source module RankX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

def hole (K : ℕ) := (half K).erase F4
theorem holeSub (K : ℕ) : hole K ⊆ half K := Finset.erase_subset _ _
theorem holeSize : (hole K).card = if K < 4 then count K else count K-1 := by
  by_cases a : K < 4
  · have h : F4 ∉ half K := by simp [coords,F4,force];omega
    simp [hole,h,halfSize,a]
  have h : F4 ∈ half K := by simp [coords,F4,force];omega
  simp [hole,Finset.card_erase_of_mem h,halfSize,a]
theorem holeMem {p : Wave} : has (hole K) p ↔ p ∈ band K ∧ p ≠ 0 ∧ p ≠ F4 ∧ p ≠ -F4 := by
  simp only [has,hole,Finset.mem_erase,coords,band,mem_ofPred_eq,ne_eq,Prod.ext_iff,
    Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,F4,force];omega
def live (K : ℕ) (p q : Wave) := has (hole K) p ∧ has (hole K) q ∧ has (hole K) (p+q) ∧ Active p q (-(p+q))
theorem vh (hk : 2 ≤ K) {i j : ℤ} (a : 2 ≤ i) (b : i ≤ K) (c : -(K:ℤ) ≤ j) (d : j < K) :
    live K (i,j) (0,1) := by
  refine ⟨?_,?_,?_,add_neg_cancel _,?_,?_,?_,?_⟩
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [det];omega
  · simp [energy];norm_cast;nlinarith [sq_nonneg j]
  · rw [eneg]
    simp [energy];norm_cast;nlinarith [sq_nonneg (j+1)]
  · rw [eneg]
    simp [energy];norm_cast;intro e
    have : 2*j+1=0 := by nlinarith
    omega
theorem hh (hk : 2 ≤ K) {i j : ℤ} (a : 1 ≤ i) (b : i < K)
    (c : -(K:ℤ) ≤ j) (d : j ≤ K) (e : j ≠ 0) : live K (i,j) (1,0) := by
  refine ⟨?_,?_,?_,add_neg_cancel _,?_,?_,?_,?_⟩
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [det,e]
  · simp [energy];norm_cast;nlinarith [show j^2>0 by positivity]
  · rw [eneg]
    simp [energy];norm_cast;nlinarith [sq_nonneg j]
  · rw [eneg]
    simp [energy];norm_cast;nlinarith
theorem cross (hk : 2 ≤ K) {j : ℤ} (l : 2 ≤ j) (u : j ≤ K) (e : j ≠ 4) :
    live K (0,j) (1,0) := by
  refine ⟨?_,?_,?_,add_neg_cancel _,?_,?_,?_,?_⟩
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [holeMem,band,Prod.ext_iff,F4,force];omega
  · simp [det];omega
  · simp only [energy,Int.cast_zero,Int.cast_one,zero_pow (by decide : 2 ≠ 0),one_pow,zero_add,add_zero]; norm_cast; nlinarith
  · rw [eneg]
    simp [energy];omega
  · simp [energy]
theorem grow {l r : ℤ} {P : ℤ → Prop} (start : P l)
    (step : ∀ i, l ≤ i → i < r → P i → P (i+1)) (j : ℤ) (lo : l ≤ j) (hi : j ≤ r) : P j := by
  by_cases a : l=j
  · exact a ▸ start
  have t := step (j-1) (by omega) (by omega) (grow start step (j-1) (by omega) (by omega))
  simpa using t
termination_by (j-l).toNat
decreasing_by omega
theorem rigid (hk : 2 ≤ K) (v : V (hole K)) (a : angle v (1,0)=0) (b : angle v (0,1)=0)
    (g : ∀ p q, live K p q → row (hole K) (p,q) v=0) : v=0 := by
  let f := fun (i j : ℤ) => angle v (i,j)
  have plus (p q : Wave) (l : live K p q) : angle v (p+q) = angle v p + angle v q :=
    (sub_eq_zero.mp (show angle v p+angle v q-angle v (p+q)=0 from g p q l)).symm
  have column (i : ℤ) (li : 2 ≤ i) (ui : i ≤ K) (j : ℤ) (lj : -(K:ℤ) ≤ j) (uj : j ≤ K) :
      f i j = f i (-(K:ℤ)) := by
    refine grow (P:=fun k => f i k=f i (-(K:ℤ))) rfl ?_ j lj uj
    · intro j lj hj ih
      have t := plus _ _ (vh hk li ui lj (by omega))
      rw [b,add_zero] at t
      exact (show f i (j+1)=f i j by simpa [f] using t).trans ih
  have line (j : ℤ) (lj : -(K:ℤ) ≤ j) (uj : j ≤ K) (nj : j ≠ 0)
      (i : ℤ) (li : 1 ≤ i) (ui : i ≤ K) : f i j=f 1 j := by
    refine grow (P:=fun k => f k j=f 1 j) rfl ?_ i li ui
    · intro i li hi ih
      have t := plus _ _ (hh hk li (by omega) lj uj nj)
      rw [a,add_zero] at t
      exact (show f (i+1) j=f i j by simpa [f] using t).trans ih
  have const' (j : ℤ) (lj : -(K:ℤ) ≤ j) (uj : j ≤ K) (nj : j ≠ 0) :
      f 1 j=f 2 (-(K:ℤ)) :=
    (line j lj uj nj 2 (by omega) (by omega)).symm.trans (column 2 le_rfl (by omega) j lj uj)
  have extra : live K (0,2) (1,-2) := by
    refine ⟨?_,?_,?_,add_neg_cancel _,?_,?_,?_,?_⟩ <;>
      norm_num [holeMem,band,Prod.ext_iff,F4,force,det,energy] <;> omega
  have k := plus _ _ extra
  have j := plus _ _ (cross hk (j:=2) le_rfl (by omega) (by decide))
  norm_num [a] at k j
  have both : f 2 (-(K:ℤ))=0 := by
    have u := const' 2 (by omega) (by omega) (by decide)
    have w := const' (-2) (by omega) (by omega) (by decide)
    unfold f at *
    linarith
  have flat (i j : ℤ) (li : 1 ≤ i) (ui : i ≤ K) (lj : -(K:ℤ) ≤ j) (uj : j ≤ K) (nj : j ≠ 0) :
      f i j=0 := (line j lj uj nj i li ui).trans ((const' j lj uj nj).trans both)
  funext p
  rw [← atPos p.2 v]
  change angle v p.val = 0
  obtain ⟨⟨i,j⟩,t⟩ := p
  have t' := t
  simp only [hole,Finset.mem_erase,coords,ne_eq,Prod.ext_iff,F4,force] at t'
  by_cases z : i=0
  · subst i
    by_cases o : j=1
    · subst j;exact b
    have u := plus _ _ (cross hk (j:=j) (by omega) (by omega) (by omega))
    have w := flat 1 j (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [a, f] at u w
    exact u.symm.trans w
  by_cases o : j=0
  · subst j
    by_cases e : i=1
    · subst i;exact a
    have u := column i (by omega) (by omega) 0 (by omega) (by omega)
    exact u.trans (flat _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  exact flat i j (by omega) (by omega) (by omega) (by omega) o
end XP
end

-- Source module TwistX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

abbrev D (K : ℕ) := V (hole K)
def Short (K : ℕ) := {J : Finset Key // J.card < cost K}
theorem missed (J : Short K) : ∃ v : D K, (∀ a ∈ J.val, row (hole K) a v=0) ∧
    ∃ p q, live K p q ∧ row (hole K) (p,q) v ≠ 0 := by
  let S := hole K
  let r : D K →ₗ[ℝ] (↥J.val → ℝ) := LinearMap.pi fun i => row S i.val
  let L := r.prod ((get S (1,0)).prod (get S (0,1)))
  have b := J.property
  unfold cost at b
  have hk : 2 ≤ K := by split at b <;> omega
  by_contra! e
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    have H : L v = 0 := hv
    have k : ∀ a ∈ J.val, row S a v = 0 :=
      fun a ha => congrFun (congrArg Prod.fst H) ⟨a,ha⟩
    exact rigid hk v (congrArg Prod.fst (congrArg Prod.snd H))
      (congrArg Prod.snd (congrArg Prod.snd H)) (e v k)
  have f := LinearMap.finrank_le_finrank_of_injective inj
  simp only [D,V,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Fintype.card_coe,holeSize] at f
  by_cases a : K < 4 <;> simp [a,show ¬ K ≤ 1 by omega] at b f <;> omega

def Blank (K : ℕ) (x : NS.Field) := Initial K x ∧ x F4=0
variable {v : D K} {p q : Wave}
theorem Blank.off (h : Blank K x) (t : ¬has (hole K) p) : x p=0 := by
  rw [holeMem] at t
  by_cases a : p ∈ band K
  · by_cases b : p=0
    · exact b ▸ h.1.2.1
    by_cases c : p=F4
    · exact c ▸ h.2
    have e : p= -F4 := by by_contra d;exact t ⟨a,b,c,d⟩
    rw [e,h.1.1 F4,h.2,map_zero]
  exact h.1.2.2 _ a
theorem oddA (v : D K) (p : Wave) : angle v (-p) = -angle v p := by
  by_cases h : has (hole K) p
  · exact getNeg (holeSub K) v h
  simp only [has,not_or] at h
  simp [angle,get,h.1,h.2]
def shift (x : NS.Field) (s : ℝ) : NS.Field := fun p => turnP (s*p.2)*x p
def twist (x : NS.Field) (v : D K) (t : ℝ) : NS.Field := fun p => turnP (t*angle v p)*x p
theorem shiftB (h : Blank K x) (s : ℝ) : Blank K (shift x s) := by
  refine ⟨⟨fun p => ?_,by simp [shift,h.1.2.1],fun p hp => by simp [shift,h.1.2.2 p hp]⟩,by simp [shift,h.2]⟩
  simp [shift,h.1.1 p,turnNeg]
theorem twistB (h : Blank K x) (v : D K) (t : ℝ) : Blank K (twist x v t) := by
  refine ⟨⟨fun p => ?_,by simp [twist,h.1.2.1],fun p hp => by simp [twist,h.1.2.2 p hp]⟩,by simp [twist,h.2]⟩
  simp [twist,h.1.1 p,oddA,turnNeg]
theorem shiftI (x : NS.Field) (s : ℝ) : adv (shift x s) F4 = turnP (s*4)*adv x F4 := by
  rw [adv,adv,← tsum_mul_left]
  apply tsum_congr;intro p
  have e : s*p.2+s*(F4-p).2=s*4 := by simp [F4,force];ring
  unfold NS.term shift
  rw [mul_mul_mul_comm (turnP _) (x p),← turnAdd,e];ring
theorem shiftProd (x : NS.Field) (s : ℝ) (a : Key) :
    Link.prod (shift x s) a = Link.prod x a := by
  unfold Link.prod shift
  rw [mul_mul_mul_comm _ (x a.1) _ (x a.2),mul_mul_mul_comm
    (turnP _ * _ ) (x a.1*x a.2),← turnAdd,← turnAdd,
    show s*a.1.2 + s*a.2.2 + s*(-(a.1+a.2)).2 = 0 by simp;ring,turn0,one_mul]
theorem shiftR (x : NS.Field) (s : ℝ) : rawT (shift x s) = rawT x := by
  apply tsum_congr;intro a
  change coeff a * Link.prod (shift x s) a=coeff a * Link.prod x a
  rw [shiftProd]
theorem twistProd (x : NS.Field) (t : ℝ) (a : Key) :
    Link.prod (twist x v t) a = (turnP (t*row (hole K) a v)*(x a.1*x a.2*x (-(a.1+a.2)))).re := by
  unfold Link.prod twist
  rw [mul_mul_mul_comm _ (x a.1) _ (x a.2),mul_mul_mul_comm (turnP _ * _ ) (x a.1*x a.2),
    ← turnAdd,← turnAdd,oddA]
  simp only [angle,row,LinearMap.sub_apply,LinearMap.add_apply]
  congr 3;ring
theorem zeroTwist (x : NS.Field) (v : D K) : twist x v 0 = x := by ext1;simp [twist]
theorem zeroShift (x : NS.Field) : shift x 0 = x := by ext1;simp [shift]
end XP
end

-- Source module DenseX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

open XR
theorem genericPoly [Fintype I] {f : (I → ℝ) → ℝ} (h : Poly f) {b} (hb : f b ≠ 0) :
    IsOpen {v | f v ≠ 0} ∧ Dense {v | f v ≠ 0} := by
  refine ⟨isOpen_ne_fun h.diff.continuous continuous_const, dense_iff_inter_open.mpr ?_⟩
  rintro U o ⟨x,hx⟩
  let L := fun (t : ℝ) i => x i + t*(b i-x i)
  have e : L 1=b := by ext;simp [L]
  have z : L 0=x := by ext;simp [L]
  have cp : Continuous L := by unfold L;fun_prop
  have rep : ∃ q : Polynomial ℝ, ∀ t, f (L t)=q.eval t := by
    obtain ⟨p,hp⟩ := h
    simp_rw [←hp]
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨Polynomial.C a,fun t => by simp⟩
    | add a b h k =>
      obtain ⟨f,h⟩ := h
      obtain ⟨g,k⟩ := k
      exact ⟨f+g,fun t => by rw [map_add,h,k,Polynomial.eval_add]⟩
    | mul_X a i h =>
      obtain ⟨f,h⟩ := h
      exact ⟨f*(Polynomial.C (x i)+Polynomial.X*Polynomial.C (b i-x i)),fun t => by simp [h,L]⟩
  obtain ⟨q,hq⟩ := rep
  have hn : q ≠ 0 := by intro a;apply hb;rw [←e,hq,a,Polynomial.eval_zero]
  have cl : IsClosed ({x | q.IsRoot x} \ {0}) := (Polynomial.finite_setOfPred_isRoot hn).sdiff.isClosed
  have ev : ∀ᶠ t in small, f (L t) ≠ 0 := by
    have H := cl.isOpen_compl.mem_nhds (show (0:ℝ) ∈ ({x | q.IsRoot x} \ {0})ᶜ by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds H, self_mem_nhdsWithin] with t ht h0
    rw [hq]
    exact fun eq => ht ⟨eq,ne_of_gt h0⟩
  obtain ⟨t,a,d⟩ := (ev.and (eventually_nhdsWithin_of_eventually_nhds
    ((cp.tendsto 0).eventually (o.mem_nhds (z.symm ▸ hx : L 0 ∈ U))))).exists
  exact ⟨L t,d,a⟩
def mask (w : XR.V K) (p : Wave) :=
  if has (hole K) p then (wire w p + conj (wire w (-p))) * ((2:ℂ)⁻¹) else 0
theorem blankMask (w : XR.V K) : Blank K (mask w) := by
  refine ⟨⟨fun p => ?_,by simp [mask,holeMem],fun p hp => by simp [mask,holeMem,hp]⟩,by simp [mask,holeMem]⟩
  have e : has (hole K) (-p) ↔ has (hole K) p := by simp [has,or_comm]
  have two : conj (2:ℂ)=2 := by rw [←one_add_one_eq_two,map_add,map_one]
  simp [mask,e,two,apply_ite (conj : ℂ → ℂ),add_comm]
theorem maskRead (h : Blank K x) : mask (read K x) = x := by
  ext1 p
  unfold mask
  rw [retrieve h.1.2.2,h.1.1 p,starRingEnd_self_apply]
  split
  · ring
  · exact (h.off (by assumption)).symm
theorem pMask (p : Wave) : PC (fun w : XR.V K => mask w p) := by
  unfold mask
  by_cases a : has (hole K) p
  · simp only [ite_eq_left a]
    have b := pWire (K:=K) (v:=id) (fun i => px i) p
    have c := (pWire (K:=K) (v:=id) (fun i => px i) (-p)).conjug
    exact PC.mul ⟨b.1.add c.1,b.2.add c.2⟩ (cc _)
  simp only [ite_eq_right a];exact cc _
theorem pRaw {f : XR.V K → NS.Field} (b : ∀ w, Blank K (f w)) (c : ∀ p, PC (fun w => f w p)) :
    Poly (fun w => rawT (f w)) := by
  have e (w) : rawT (f w) = ∑ a ∈ Box K ×ˢ Box K, coeff a * Link.prod (f w) a := by
    simpa only [retrieve (b w).1.2.2] using rawSum (read K (f w))
  simp_rw [e]
  exact polySum _ fun i => (pc _).mul (((c _).mul (c _)).mul (c _)).1
theorem contAdv {A : Type} [TopologicalSpace A] {f : A → NS.Field}
    (b : ∀ w, Blank K (f w)) (c : ∀ p, Continuous (fun w => f w p)) :
    Continuous (fun w => adv (f w) F4) := by
  have e (w) : adv (f w) F4 = ∑ p ∈ Box K, NS.term (f w) F4 p :=
    tsum_eq_sum fun p h => by simp [NS.term,(b w).1.2.2 p (mt memBox.mpr h)]
  simp_rw [e,NS.term]
  fun_prop
theorem cMask (p : Wave) : Continuous (fun w : XR.V K => mask w p) := by
  have h := pMask (K:=K) p
  simpa only [Pi.mul_def,Pi.add_def,Function.comp_def,Complex.re_add_im] using
    (Complex.continuous_ofReal.comp h.1.diff.continuous).add
      ((Complex.continuous_ofReal.comp h.2.diff.continuous).mul (continuous_const (y:=Complex.I)))
end XP
end

-- Source module CommonX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

open XR
theorem testWave {p q : Wave} (e : live K p q) {v : D K} (nv : row (hole K) (p,q) v ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ t : ℝ, 0 < t ∧ t < r ∧
      ∃ x, Blank K x ∧ rawT (twist x v t) ≠ rawT x := by
  let k := -(p+q)
  let a := row (hole K) (p,q) v
  have g : Active p q k := e.2.2.2
  let u := diag 1 norm_one
  let x := wave p q k u
  have b (z : Wave) (hz : z ∈ six p q k) : has (hole K) z := by
    have d : has (hole K) k := hasNeg e.2.2.1
    simp only [six,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [e.1,e.2.1,d,hasNeg e.1,hasNeg e.2.1,hasNeg d]
  have h : Blank K x := by
    refine ⟨⟨g.reality u,outside _ _ _ u _ (fun t => (holeMem.mp (b _ t)).2.1 rfl),
      fun z hz => outside _ _ _ u _ (fun t => hz (holeMem.mp (b _ t)).1)⟩,
      outside _ _ _ u _ (fun t => (holeMem.mp (b _ t)).2.2.1 rfl)⟩
  have c : Tendsto (fun t : ℝ => t*a) small (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_id.mul (continuous_const (y:=a))).tendsto (0:ℝ)).mono_left
      (show small ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨t,ht,ht'⟩ := ((c.eventually (lock (one_ne_zero : (1:ℂ) ≠ 0))).and
    (show ∀ᶠ t in small, t ∈ Ioo 0 r from Ioo_mem_nhdsGT hr)).exists
  refine ⟨t,ht'.1,ht'.2,x,h,?_⟩
  have sx : Supported (↑(six p q k)) x := outside _ _ _ _
  have st : Supported (↑(six p q k)) (twist x v t) := fun z hz => by simp [twist,sx z hz]
  rw [g.contraction (twistB h v t).1.1 st,g.contraction h.1.1 sx]
  intro d
  have d' : Link.prod (twist x v t) (p,q) = Link.prod x (p,q) := mul_left_cancel₀ g.nonzero d
  rw [twistProd,Link.prod] at d'
  obtain ⟨l,m,n,_⟩ := g.atSix u
  have j : x p*x q*x (-(p+q))=1 := by change wave p q k u p*wave p q k u q*wave p q k u k=1;rw [l,m,n];simp [u,diag]
  change (turnP (t*a)*(x p*x q*x (-(p+q)))).re=(x p*x q*x (-(p+q))).re at d'
  rw [j] at d'
  exact mul_ne_zero ht'.1.ne' nv (ht d')
def dir (J : Short K) := Classical.choose (missed J)
theorem common : ∃ x, Blank K x ∧
    ((adv x F4).im ≠ 0 ∨ ∀ z, Blank K z → adv z F4=0) ∧
    ∀ J : Short K, ∀ n : ℕ, ∃ t : ℝ, 0<t ∧ t<1/((n:ℝ)+1) ∧ rawT (twist x (dir J) t) ≠ rawT x := by
  have A (i : Short K × ℕ) : ∃ t : ℝ, 0<t ∧ t<1/((i.2:ℝ)+1) ∧
      ∃ x, Blank K x ∧ rawT (twist x (dir i.1) t) ≠ rawT x := by
    obtain ⟨p,q,e,v⟩ := (Classical.choose_spec (missed i.1)).2
    exact testWave e v (by positivity)
  choose t u l b using A
  let f := fun (i : Short K × ℕ) (w : XR.V K) =>
    rawT (twist (mask w) (dir i.1) (t i)) - rawT (mask w)
  have both (i : Short K × ℕ) : IsOpen {w | f i w ≠ 0} ∧ Dense {w | f i w ≠ 0} := by
    obtain ⟨x,h,d⟩ := b i
    apply genericPoly (b:=read K x)
    · apply Poly.sub _ (pRaw blankMask pMask)
      apply pRaw (fun w => twistB (blankMask w) _ _)
      intro p; exact (cc _).mul (pMask p)
    · unfold f;rw [maskRead h];exact sub_ne_zero.mpr d
  let : Countable (Short K) := by unfold Short;infer_instance
  have dense := dense_iInter_of_isOpen (fun i => (both i).1) (fun i => (both i).2)
  let U := {w : XR.V K | (adv (mask w) F4).im ≠ 0 ∨ ∀ z, Blank K z → adv z F4=0}
  have o : IsOpen U := by
    by_cases h : ∀ z, Blank K z → adv z F4=0
    · have eq : U = univ := eq_univ_of_forall (fun _ => Or.inr h)
      rw [eq];exact isOpen_univ
    simp only [U,h,or_false]
    exact isOpen_ne_fun (Complex.continuous_im.comp (contAdv blankMask cMask)) continuous_const
  have non : U.Nonempty := by
    by_cases h : ∀ z, Blank K z → adv z F4=0
    · exact ⟨0,.inr h⟩
    push Not at h
    obtain ⟨x,h,d⟩ := h
    by_cases c : (adv x F4).im=0
    · let s := Real.pi/2/4
      refine ⟨read K (shift x s),.inl ?_⟩
      rw [maskRead (shiftB h s),shiftI,show s*4=Real.pi/2 by unfold s;ring]
      simp [turnP,Complex.mul_im,c]
      exact fun q => d (Complex.ext q c)
    exact ⟨read K x,.inl (by rw [maskRead h];exact c)⟩
  obtain ⟨w,good,p⟩ := dense.exists_mem_open o non
  refine ⟨mask w,blankMask w,p,fun J n => ⟨t (J,n),u _,l _,?_⟩⟩
  exact sub_ne_zero.mp (mem_iInter.mp good (J,n))
end XP
end

-- Source module CorrectX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem repair {f : ℝ → ℂ} (c : Continuous f) (n : (f 0).im ≠ 0) :
    ∃ s : ℝ → ℝ, Tendsto s (𝓝 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (turnP (s t*4)*f t).re=(f 0).re := by
  let a := (f 0).re
  let b := (f 0).im
  let d := fun t => ‖f t‖^2 - a^2
  have E : d 0=b^2 := by simp [d,a,b,Complex.sq_norm,Complex.normSq_apply];ring
  let M := fun t => b*Real.sqrt (d t/b^2)
  let z := fun t => (a:ℂ)+M t*Complex.I
  have cz : Continuous z := by unfold z M d;fun_prop
  have nz : f 0 ≠ 0 := fun e => n (by rw [e];rfl)
  have n' : b ≠ 0 := n
  have z0 : z 0=f 0 := by
    simp only [z,M,E,div_self (pow_ne_zero 2 n'),Real.sqrt_one,mul_one]
    exact Complex.re_add_im _
  let g := fun t => z t / f t
  have gl : Tendsto g (𝓝 0) (𝓝 1) := by
    simpa only [Pi.div_def,g,z0,div_self nz] using ((cz.tendsto 0).div (c.tendsto 0) nz)
  refine ⟨fun t => (g t).arg/4,?_,?_⟩
  · have u := ((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp gl).div_const 4
    simpa [Function.comp_def] using u
  have hd : 0 < d 0 := by rw [E];exact sq_pos_of_ne_zero n'
  have cd : Continuous d := by unfold d;fun_prop
  filter_upwards [cd.continuousAt.eventually (lt_mem_nhds hd),
    c.continuousAt.eventually (isOpen_ne.mem_nhds nz)] with t ht he
  have m : (M t)^2=d t := by
    unfold M;rw [mul_pow,Real.sq_sqrt (div_nonneg (le_of_lt ht) (sq_nonneg _))]
    field_simp
  have e : ‖z t‖=‖f t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z]
    unfold d at m
    nlinarith
  have w := Complex.norm_mul_exp_arg_mul_I (g t)
  have l : ‖g t‖=1 := by rw [show g t=z t/f t from rfl,norm_div,e,div_self (norm_ne_zero_iff.mpr he)]
  rw [l,Complex.ofReal_one,one_mul] at w
  rw [div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),turnP,w,show g t=z t/f t from rfl,div_mul_cancel₀ _ he]
  simp [z,a]
theorem nearby (h : Blank K x)
    (u : (adv x F4).im ≠ 0 ∨ ∀ z, Blank K z → adv z F4=0)
    (J : Short K) (m : ℕ) {d : ℝ} (hd : 0 < d)
    (bad : ∀ n : ℕ, ∃ t : ℝ, 0<t ∧ t<1/((n:ℝ)+1) ∧ rawT (twist x (dir J) t) ≠ rawT x) :
    ∃ y : Shell K J.val x, Sob m d (y.state-x) ∧ rawT y.state ≠ rawT x := by
  let v := dir J
  let f := fun t => adv (twist x v t) F4
  have z : f 0=adv x F4 := by simp [f,zeroTwist]
  have sol : ∃ s : ℝ → ℝ, Tendsto s (𝓝 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (turnP (s t*4)*f t).re=(f 0).re := by
    rcases u with a|a
    · exact repair (contAdv (fun t => twistB h v t) (by intro p;unfold twist turnP;fun_prop)) (by rw [z];exact a)
    exact ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun t => by
      simp only [f,a _ (twistB h v t),a _ (twistB h v 0),mul_zero]⟩
  obtain ⟨s,c,eq⟩ := sol
  let F := fun w : ℝ × ℝ => shift (twist x v w.1) w.2
  have cf (p : Wave) : Continuous (fun w => F w p) := by unfold F twist shift turnP;fun_prop
  obtain ⟨r,r0,near⟩ := nearSob (x:=((0,0):ℝ × ℝ)) cf
    (fun w => (shiftB (twistB h v w.1) w.2).1.2.2) hd m
  have cv : Tendsto (fun t => (t,s t)) (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds c
  obtain ⟨l,p,w⟩ := Metric.mem_nhds_iff.mp (eq.and (Metric.tendsto_nhds.mp cv r r0))
  obtain ⟨n,en⟩ := exists_nat_one_div_lt p
  obtain ⟨t,t0,lt,diff⟩ := bad n
  obtain ⟨e,g⟩ := w (show t ∈ Metric.ball 0 l by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos t0];exact lt.trans en)
  have hx := shiftB (twistB h v t) (s t)
  have ma : Match ↑J.val (F (t,s t)) x := by
    refine ⟨fun k => ?_,by rw [show F (t,s t) F4=0 from hx.2,h.2],?_,fun a ha => ?_⟩
    · simp only [F,shift,twist,norm_mul,turnP,Complex.norm_exp_ofReal_mul_I,one_mul]
    · unfold F;rw [shiftI];exact e.trans (congrArg Complex.re z)
    · unfold F;rw [shiftProd,twistProd,show row (hole K) a v=0 from (Classical.choose_spec (missed J)).1 a ha,
        mul_zero,turn0,one_mul];rfl
  refine ⟨⟨F (t,s t),hx.1,ma⟩,?_,?_⟩
  · have j := near (t,s t) g.le
    rw [show F (0,0)=x by simp [F,zeroTwist,zeroShift]] at j
    exact j
  · exact (shiftR _ _).trans_ne diff
end XP
end

-- Source module MinimaxX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

open XR
theorem oneLocal (hv : 0 < ν) (hm : 12 ≤ m) (h : Initial K x) (ok : CostAt K m ν J x 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ y : Shell K J x, Sob m d (y.state-x) → rawT y.state=rawT x := by
  obtain ⟨d,s,p,q,G⟩ := ok
  obtain ⟨Y,b,r,r0,W⟩ := priceModel hv hm h J
  let D := min d r
  have P : 0 < D := lt_min p r0
  refine ⟨D,P,fun y near => ?_⟩
  let L := gain gainF (2*ν)
  have lh : 0 < L := by unfold L gain; positivity
  by_contra e
  have a : 0 < |rawT y.state-rawT x| := abs_pos.mpr (sub_ne_zero.mpr e)
  let t := min (min s r) (|rawT y.state-rawT x|/(4*L))
  have pt : 0 < t := lt_min (lt_min q r0) (by positivity)
  have le : t ≤ min s r := min_le_left _ _
  obtain ⟨E,M⟩ := W D t P (min_le_right _ _) pt (le.trans (min_le_right _ _))
  obtain ⟨book,g⟩ := G t pt (le.trans (min_le_left _ _))
  obtain ⟨A,H⟩ := (M 1).mp ⟨book,fun u i j => g u i (j.mono (min_le_left _ _))⟩
  have f (z : Shell K J x) (hz : z ∈ XR.inside m D) :
      (jet ν z).2 ∈ Icc ((readout b gainF (2*ν) t (A 0 t)).2-L*t)
        ((readout b gainF (2*ν) t (A 0 t)).2+L*t) := by
    obtain ⟨i,r'⟩ := H z hz
    rw [show i=0 from Subsingleton.elim _ _] at r'
    have tt : t ∈ Icc t (2*t) := ⟨le_rfl,by linarith⟩
    exact (decode (by positivity) pt (E z hz t tt) (r' t tt)).2
  obtain ⟨u,v⟩ := f y near
  obtain ⟨j,k⟩ := f (base J h) (centerIn h m J P)
  have U : |rawT y.state-rawT x| ≤ 2*(L*t) := by
    rw [← (jetDelta hm ν h y).2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have c := (le_div_iff₀ (by positivity : 0 < 4*L)).mp (show t ≤ |rawT y.state-rawT x|/(4*L) from min_le_right _ _)
  linarith
theorem commonLoss (K : ℕ) (hv : 0 < ν) (hm : 12 ≤ m) :
    ∃ x, Initial K x ∧ ∀ J : Finset Key, J.card < cost K → ¬RecurrentZ K m ν J x := by
  obtain ⟨x,h,a,b⟩ := common (K:=K)
  refine ⟨x,h.1,fun J j H => ?_⟩
  obtain ⟨d,p,g⟩ := oneLocal hv hm h.1 ((scalarCollapse hv hm h.1).mp H)
  obtain ⟨y,hy,t⟩ := nearby h a ⟨J,j⟩ m p (b _)
  exact t (g y hy)
def PlanOK (K m : ℕ) (ν : ℝ) (n : ℕ) :=
  ∀ S ⊆ half K, ∃ J : Finset Key, J.card ≤ n ∧
    ∀ x, Initial K x → Occupies S x → ∃ k, CostAt K m ν J x k
theorem sharpSupport (K : ℕ) (hv : 0 < ν) (hm : 12 ≤ m) :
    IsLeast {n | PlanOK K m ν n} (cost K) := by
  constructor
  · intro S s
    obtain ⟨J,j,c⟩ := supportUpper hv hm s
    refine ⟨J,j,fun x h o => ⟨1,?_⟩⟩
    obtain ⟨r,p,g⟩ := c x h o
    exact ⟨r,r,p,p,fun t a b => (g r t p le_rfl a b).1⟩
  intro n hn
  by_contra! e
  obtain ⟨x,h,a⟩ := commonLoss K hv hm
  obtain ⟨S,s,o⟩ := supportExists h
  obtain ⟨J,j,c⟩ := hn S s
  obtain ⟨k,d,r,p,q,g⟩ := c x h o
  apply a J (j.trans_lt e)
  refine ⟨k,d,p,fun s hs => ?_⟩
  let t := min r s
  have t0 : 0 < t := lt_min q hs
  obtain ⟨D,H⟩ := g t t0 (min_le_left _ _)
  refine ⟨t,t0,min_le_right _ _,fun i => (D i t).2,fun u i m a _ r => ?_⟩
  obtain ⟨l,L⟩ := H u i m a r
  exact ⟨l,(L t ⟨le_rfl,by linarith⟩).2⟩
end XP
end

-- Source module SequentialX
noncomputable section
namespace XP
open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

def game : ℕ → Type
  | 0 => Unit
  | n+1 => Option (Key × (ℝ → game n))
def trace : {n : ℕ} → game n → NS.Field → List (Key × ℝ)
  | 0, _, _ => []
  | _+1, none, _ => []
  | _+1, some (a,f), x => (a,Link.prod x a) :: trace (f (Link.prod x a)) x
def questions {n} (g : game n) (x : NS.Field) := ((trace g x).map Prod.fst).toFinset
theorem budgetTrace {n} (g : game n) (x : NS.Field) : (questions g x).card ≤ n := by
  induction n with
  | zero => simp [questions,trace]
  | succ n ih =>
    cases g with
    | none => simp [questions,trace]
    | some t =>
      simp only [questions,trace,List.map_cons,List.toFinset_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
theorem sameTrace {n} (g : game n) {y : NS.Field}
    (h : ∀ a ∈ questions g x, Link.prod y a=Link.prod x a) : trace g y=trace g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases g with
    | none => rfl
    | some t =>
      simp only [questions,trace,List.map_cons,List.toFinset_cons,Finset.forall_mem_insert] at h
      rw [trace,trace,h.1,ih _ h.2]
def localFailure (K m : ℕ) (ν : ℝ) (x : NS.Field) (k : ℕ) (d t : ℝ) (n : ℕ) :=
  ∀ (g : game n) (D : Fin k → ℝ), ∃ u : Trajectory,
    Initial K (u 0) ∧ Sob m d (u 0-x) ∧ Match ∅ (u 0) x ∧ trace g (u 0) = trace g x ∧
    Strong m u ∧ Runs m ν (2*t) u ∧ ∀ i, t^3 < |(outputEZ u t).2-D i|
theorem sequential (K : ℕ) (hv : 0 < ν) (hm : 12 ≤ m) :
    ∃ x, Initial K x ∧ ∀ (k : ℕ) (d : ℝ), 0<d →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℕ, n < cost K → localFailure K m ν x k d t n := by
  obtain ⟨x,hx,L⟩ := commonLoss K hv hm
  refine ⟨x,hx,fun k d hd => ?_⟩
  let G := Box K ×ˢ Box K
  have E : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ J ∈ G.powerset, J.card < cost K → ∀ D : Fin k → ℝ,
      ∃ u : Trajectory, Initial K (u 0) ∧ Sob m d (u 0-x) ∧ Match ↑J (u 0) x ∧
      Strong m u ∧ Runs m ν (2*t) u ∧ ∀ i, t^3 < |(outputEZ u t).2-D i| := by
    apply (eventually_all_finite G.powerset.finite_toSet).mpr
    intro J _
    by_cases b : J.card < cost K
    · have l := L J b
      unfold RecurrentZ at l
      push Not at l
      obtain ⟨s,p,g⟩ := l k d hd
      filter_upwards [Ioc_mem_nhdsGT p] with t ht _
      exact g t ht.1 ht.2
    exact Eventually.of_forall fun _ h => (b h).elim
  filter_upwards [E] with t ht n small g D
  let J := questions g x ∩ G
  have j : J ∈ G.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have b : J.card < cost K := lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left)
    ((budgetTrace g x).trans_lt small)
  obtain ⟨u,i,s,m,r,z,e⟩ := ht J j b D
  refine ⟨u,i,s,⟨m.1,m.2.1,m.2.2.1,by simp⟩,sameTrace g ?_,r,z,e⟩
  intro a ha
  by_cases q : a ∈ G
  · exact m.2.2.2 _ (Finset.mem_inter.mpr ⟨ha,q⟩)
  simp only [G,Finset.mem_product,memBox,not_and] at q
  by_cases p : a.1 ∈ band K
  · simp [Link.prod,i.2.2 _ (q p),hx.2.2 _ (q p)]
  simp [Link.prod,i.2.2 _ p,hx.2.2 _ p]
end XP
end

-- Source module LimitX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem exactPower {w : ℝ → ℝ} (g : Graph w) {a b : ℕ} (p : 0 < b)
    (rate : Rate w ((a:ℝ)/b)) :
    ∃ c : ℝ, 0<c ∧ Tendsto (fun t => w t / t^((a:ℝ)/b)) small (𝓝 c) := by
  let r := (a:ℝ)/b
  let f := fun t => w t/t^r
  obtain ⟨l,L,u,_,h⟩ := rate
  have B : ∀ᶠ t in small, 0<t ∧ l ≤ f t ∧ f t ≤ L := by
    filter_upwards [self_mem_nhdsWithin,h] with t (ht : 0<t) ht'
    exact ⟨ht,(le_div_iff₀ (by positivity)).mpr ht'.1,(div_le_iff₀ (by positivity)).mpr ht'.2⟩
  let S := {y : ℝ | ∀ᶠ t in small, y ≤ f t}
  have low : l ∈ S := B.mono (fun _ q => q.2.1)
  have bd : BddAbove S := by
    refine ⟨L,fun y hy => ?_⟩
    obtain ⟨_,i,j⟩ := (B.and (show ∀ᶠ t in small, y ≤ f t from hy)).exists
    exact j.trans i.2.2
  have pos := u.trans_le (le_csSup bd low)
  refine ⟨sSup S,pos,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro y hy
    obtain ⟨z,hz,hzy⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,low⟩) hy
    exact (show ∀ᶠ t in small, z ≤ f t from hz).mono (fun _ q => hzy.trans_le q)
  intro y hy
  have py := pos.trans hy
  have d := g.test (q:=fun t v => y^b*t^a ≤ v^b) (fun i j => ((pc _).mul (i.pow a)).le (j.pow b))
  have eq (t : ℝ) (ht : 0<t) : (y*t^r)^b=y^b*t^a := by
    unfold r
    rw [mul_pow,← Real.rpow_mul_natCast ht.le,div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  rcases decideGerm d with h|h
  · exfalso
    apply hy.not_ge
    apply le_csSup bd
    change ∀ᶠ t in small, y ≤ f t
    filter_upwards [B,h] with t ht ht'
    apply (le_div_iff₀ (show 0<t^r by have := ht.1;positivity)).mpr

    have w0 : 0 ≤ w t := le_trans (by have := ht.1; positivity : 0 ≤ l*t^r)
      ((le_div_iff₀ (by have := ht.1;positivity : 0<t^r)).mp ht.2.1)
    exact le_of_pow_le_pow_left₀ p.ne' w0 (by rw [eq t ht.1];exact ht')
  filter_upwards [B,h] with t ht ht'
  by_contra! e
  apply ht'
  have := ht.1
  rw [←eq t this]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity : 0<t^r)).mp e) b
theorem preciseWidth (hx : Initial K x) (m : ℕ) (J : Finset Key) :
    ∃ w : ℝ → ℝ, (∀ t, IsGreatest {y | Ach K m J x t y} (w t)) ∧
    ((∀ᶠ t in small, w t = 0) ∨ ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧
       ∃ c : ℝ, 0<c ∧ Tendsto (fun t => w t / t^((a:ℝ)/b)) small (𝓝 c) ∧
       ∀ᶠ t in small, ∀ z ∈ Icc 0 (w t), Ach K m J x t z) := by
  obtain ⟨w,mx,h⟩ := widthLaw hx m J
  refine ⟨w,mx,h.imp_right ?_⟩
  rintro ⟨a,b,p,q,r,i⟩
  obtain ⟨c,hc,g⟩ := exactPower (graphOfMax (attainedDef hx m J) mx) p r
  exact ⟨a,b,p,q,c,hc,g,i⟩
end XR
end

-- Source module OrdersX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

/-- Transfer change in the two-edge reduction, after fixing the forced derivative. -/
def changeR (a b y F t : ℝ) :=
  (-84/5*(F*t+Real.sqrt (a^2-t^2))+4/5*(F*(y-3*t)+Real.sqrt (b^2-(y-3*t)^2))) -
    (-84/5*a+4/5*(F*y+Real.sqrt (b^2-y^2)))
def other (u A B : ℝ) := (u+A+B)*(u-A-B)*(u+A-B)
theorem rationalize (u A B : ℝ) : (u-A+B)*other u A B =
    (u^2+A^2-B^2)^2-4*u^2*A^2 := by unfold other;ring
theorem quotient {a b y F c : ℝ} {n : ℕ} (p : 0 < a) (q : 0<c) (r : c^2=b^2-y^2)
    (z : 21*a≠c) (P : ℝ → ℝ) (cp : Continuous P)
    (E : ∀ t : ℝ, ((21*a-c-24*F*t)^2+441*(a^2-t^2)-(b^2-(y-3*t)^2))^2 -
      4*(21*a-c-24*F*t)^2*(441*(a^2-t^2))=t^n*P t) :
    Tendsto (fun t => changeR a b y F t/t^n) (𝓝[≠] (0:ℝ))
      (𝓝 (4/5*P 0/other (21*a-c) (21*a) c)) := by
  let u := fun t => 21*a-c-24*F*t
  let A := fun t => 21*Real.sqrt (a^2-t^2)
  let B := fun t => Real.sqrt (b^2-(y-3*t)^2)
  let D := fun t => other (u t) (A t) (B t)
  have d0 : D 0=other (21*a-c) (21*a) c := by
    simp [D,u,A,B,←r,Real.sqrt_sq p.le,Real.sqrt_sq q.le]
  have d : D 0≠0 := by
    rw [d0,other];apply mul_ne_zero
    · apply mul_ne_zero <;> linarith
    · intro h;apply z;linarith
  have cd : Continuous D := by unfold D other u A B;fun_prop
  have lim : Tendsto (fun t => 4/5*P t/D t) (𝓝 (0:ℝ)) (𝓝 (4/5*P 0/D 0)) :=
    (tendsto_const_nhds.mul (cp.tendsto 0)).div (cd.tendsto 0) d
  rw [←d0]
  apply (lim.mono_left nhdsWithin_le_nhds).congr'
  have ea : ∀ᶠ t in 𝓝 (0:ℝ), 0<a^2-t^2 :=
    (show Continuous (fun t : ℝ => a^2-t^2) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using sq_pos_of_pos p : 0<a^2-(0:ℝ)^2))
  have eb : ∀ᶠ t in 𝓝 (0:ℝ), 0<b^2-(y-3*t)^2 :=
    (show Continuous (fun t : ℝ => b^2-(y-3*t)^2) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa [←r] using sq_pos_of_pos q : 0<b^2-(y-3*(0:ℝ))^2))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ea.and (eb.and (cd.continuousAt.eventually (isOpen_ne.mem_nhds d))))] with t ht l
  have m : (A t)^2=441*(a^2-t^2) := by unfold A;rw [mul_pow,Real.sq_sqrt l.1.le];ring
  have j : (B t)^2=b^2-(y-3*t)^2 := Real.sq_sqrt l.2.1.le
  have H : (u t-A t+B t)*D t=t^n*P t := by
    unfold D;rw [rationalize,m,j];exact E t
  have C : changeR a b y F t=4/5*(u t-A t+B t) := by
    unfold changeR
    rw [show Real.sqrt (b^2-y^2)=c by rw [← r, Real.sqrt_sq q.le]]
    unfold u A B;ring
  apply (div_eq_div_iff l.2.2 (pow_ne_zero n (show t≠0 from ht))).mpr
  rw [C,mul_assoc (4/5) (u t-A t+B t),H];ring
theorem cubic :
    Tendsto (fun t => changeR (112/75) (5/4) (3/4) (3/32) t/t^3) (𝓝[≠] (0:ℝ)) (𝓝 (405/32)) := by
  have h := quotient (a:=112/75) (b:=5/4) (y:=3/4) (F:=3/32) (c:=1) (n:=3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t => 243*(5035875*t-3173632)/6400) (by fun_prop) (by intro t;ring)
  norm_num [other] at h ⊢
  exact h
theorem quartic :
    Tendsto (fun t => changeR (7/3) 1 0 0 t/t^4) (𝓝[≠] (0:ℝ)) (𝓝 (-1944/245)) := by
  have h := quotient (a:=7/3) (b:=1) (y:=0) (F:=0) (c:=1) (n:=4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 186624) continuous_const (by intro t;ring)
  norm_num [other] at h ⊢
  exact h
end XR
end

-- Source module EdgesX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

open Anchor
abbrev leftE : Wave := (1,1)
abbrev rightE : Wave := (3,1)
theorem leftOk : valid leftE := by norm_num [Anchor.valid,leftE]
theorem rightOk : valid rightE := by norm_num [Anchor.valid,rightE]
theorem oppE : leftE ≠ rightE := by decide
def Sparse (x : NS.Field) := Supported {p | site leftE rightE p} x
theorem twoEdges (rx : RealField x) (sx : Sparse x) :
    rawT x = -84/5*(ratio x leftE * conj (x F4)).re + 4/5*(ratio x rightE * conj (x F4)).re ∧
    (adv x F4).re= -8/5*(ratio x leftE).re - 8/15*(ratio x rightE).re := by
  have H (e : Wave) (he : valid e) :
      ∑ a ∈ ec e, NS.tri energy x x x a = fluxEdge e * (ratio x e*conj (x F4)).re := by
    rw [← massEdge he,massT,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    change coeff a * Link.prod x a = _
    rw [(edgeTri he.1).same rx ha,rx (below e),rx F4];rfl
  have n (a : Key) (hp : site leftE rightE a.1) (hq : site leftE rightE a.2)
      (hr : site leftE rightE (-(a.1+a.2))) : a ∈ ec leftE ∪ ec rightE := by
    obtain ⟨v,_,x,y,e⟩ := closedSite leftOk rightOk (add_neg_cancel _) hp hq hr (Or.inl (by norm_num [separated,leftE,rightE]))
    have ha : a ∈ ec v := e ▸ (show a ∈ orbit a.1 a.2 (-(a.1+a.2)) from memSelf _)
    have r : v=leftE ∨ v=rightE := by
      simp only [uses,Anchor.vert,below,leftE,rightE,Prod.ext_iff] at x y ⊢
      omega
    rw [Finset.mem_union];rcases r with rfl|rfl <;> tauto
  constructor
  · change (∑' a, NS.tri energy x x x a) = _
    rw [tsum_eq_sum (s:=ec leftE ∪ ec rightE) _, Finset.sum_union (edis leftOk rightOk oppE),
      H _ leftOk,H _ rightOk]
    · norm_num [fluxEdge,injEdge,leftE,rightE,det,below,energy]
    intro a ha
    change coeff a * Link.prod x a = 0
    by_cases p : site leftE rightE a.1
    · by_cases q : site leftE rightE a.2
      · have d : ¬site leftE rightE (-(a.1+a.2)) := fun h => ha (n a p q h)
        rw [Link.prod,sx _ d,mul_zero,Complex.zero_re,mul_zero]
      simp [Link.prod,sx _ q]
    simp [Link.prod,sx _ p]
  rw [adv,tsum_eq_sum (s:=pairE leftE ∪ pairE rightE) _,Finset.sum_union (pdis leftOk rightOk oppE),
      Complex.add_re,totalI leftOk rx,totalI rightOk rx]
  · norm_num [injEdge,leftE,rightE,det,below,energy];ring
  intro p hp
  by_cases a : site leftE rightE p
  · by_cases b : site leftE rightE (F4-p)
    · simp only [pairE,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,site,uses,Anchor.vert,
        leftE,rightE,below,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,F4,force] at a b hp
      omega
    simp [NS.term,sx _ b]
  simp [NS.term,sx _ a]
def circleZ (a t : ℝ) : ℂ := ⟨t,Real.sqrt (a^2-t^2)⟩
def pairField (a b y F t : ℝ) : NS.Field := fun p =>
  if p=F4 then ⟨F,1⟩ else if p= -F4 then ⟨F,-1⟩ else
  if p=leftE then circleZ a t else if p= -leftE then conj (circleZ a t) else
  if p=rightE then circleZ b (y-3*t) else if p= -rightE then conj (circleZ b (y-3*t)) else
  if p=below leftE ∨ p= -below leftE ∨ p=below rightE ∨ p= -below rightE then 1 else 0
variable {a b y F : ℝ}
theorem atPair (a b y F t : ℝ) :
    pairField a b y F t F4=⟨F,1⟩ ∧ ratio (pairField a b y F t) leftE=circleZ a t ∧
    ratio (pairField a b y F t) rightE=circleZ b (y-3*t) := by
  norm_num [ratio,pairField,F4,force,leftE,rightE,below,Prod.ext_iff]
theorem sparsePair (a b y F t : ℝ) : Sparse (pairField a b y F t) := by
  intro p hp
  simp only [mem_ofPred_eq,site,uses,Anchor.vert,leftE,rightE,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,F4,force] at hp
  simp only [pairField,below,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,leftE,rightE,F4,force]
  split_ifs <;> first | rfl | omega
theorem initPair (hk : 4 ≤ K) (a b y F t : ℝ) : Initial K (pairField a b y F t) := by
  refine ⟨fun p => ?_,by norm_num [pairField,Prod.ext_iff,F4,force,below,leftE,rightE],fun p hp => ?_⟩
  · simp only [pairField,neg_eq_iff_eq_neg,neg_neg,apply_ite (conj : ℂ → ℂ),starRingEnd_self_apply,map_one,map_zero]
    split_ifs <;> first | rfl | (solve | apply Complex.ext <;> simp) | (exfalso; simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,leftE,rightE,F4,force,below] at *;omega)
  apply sparsePair
  simp only [mem_ofPred_eq,site,uses,Anchor.vert,leftE,rightE,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,F4,force,band] at hp ⊢
  omega
end XR
end

-- Source module ChartX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {a b y F : ℝ}
theorem normZ {a t : ℝ} (p : 0 ≤ a^2-t^2) : ‖circleZ a t‖^2=a^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change t*t+Real.sqrt _ * Real.sqrt _ = _
  rw [Real.mul_self_sqrt p];ring
theorem recoverZ {z : ℂ} (e : ‖z‖^2=a^2) (p : 0<z.im) : z=circleZ a z.re := by
  rw [Complex.sq_norm,Complex.normSq_apply] at e
  refine Complex.ext rfl ?_
  change z.im=Real.sqrt (a^2-z.re^2)
  rw [show a^2-z.re^2=z.im^2 by nlinarith,Real.sqrt_sq p.le]
theorem pairLocal (hk : 4 ≤ K) (pa : 0<a) (pb : 0<b^2-y^2) (F : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Match ∅ (pairField a b y F t) (pairField a b y F 0) := by
  have P : ∀ᶠ t in 𝓝 (0:ℝ), 0<a^2-t^2 :=
    (show Continuous (fun t : ℝ => a^2-t^2) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using sq_pos_of_pos pa : 0<a^2-(0:ℝ)^2))
  have Q : ∀ᶠ t in 𝓝 (0:ℝ), 0<b^2-(y-3*t)^2 :=
    (show Continuous (fun t : ℝ => b^2-(y-3*t)^2) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using pb : 0<b^2-(y-3*(0:ℝ))^2))
  filter_upwards [P,Q] with t pt qt
  refine ⟨fun p => ?_,by rw [(atPair _ _ _ _ _).1,(atPair _ _ _ _ _).1],?_,by simp⟩
  · have l := normZ pt.le
    have r := normZ qt.le
    have i := normZ P.self_of_nhds.le
    have j := normZ Q.self_of_nhds.le
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    unfold pairField
    split_ifs <;> first | rfl | exact l.trans i.symm | exact r.trans j.symm |
      (rw [Complex.norm_conj,Complex.norm_conj];first | exact l.trans i.symm | exact r.trans j.symm)
  · have g (t : ℝ) := (twoEdges (initPair hk a b y F t).1 (sparsePair _ _ _ _ _)).2
    simp only [g,(atPair _ _ _ _ _).2.1,(atPair _ _ _ _ _).2.2,circleZ];ring
theorem delta (hk : 4 ≤ K) (pa : 0<a) {z : NS.Field} (rz : RealField z)
    (sz : Sparse z) (fz : z F4=⟨F,1⟩) {t : ℝ} (lz : ratio z leftE=circleZ a t)
    (rz' : ratio z rightE=circleZ b (y-3*t)) :
    rawT z - rawT (pairField a b y F 0)=changeR a b y F t := by
  obtain ⟨i,j,k⟩ := atPair a b y F 0
  rw [(twoEdges rz sz).1,(twoEdges (initPair hk a b y F 0).1 (sparsePair _ _ _ _ _)).1,
    fz,lz,rz',i,j,k]
  simp [changeR,circleZ,Complex.mul_re,Real.sqrt_sq pa.le];ring
theorem chart (hk : 4 ≤ K) (pa : 0<a) (pb : 0<b^2-y^2) (F : ℝ) (J : Finset Key) :
    let x := pairField a b y F 0
    ∀ᶠ z in 𝓝 (base J (initPair hk a b y F 0)),
       rawT z.state-rawT x=changeR a b y F (ratio z.state leftE).re := by
  intro x
  let h := initPair hk a b y F 0
  let g := base J h
  have l (e : Wave) (p : 0<(ratio x e).im) :
      ∀ᶠ z in 𝓝 g, 0<(ratio z.state e).im := by
    have c : Continuous (fun z : Shell K J x => (ratio z.state e).im) :=
      Complex.continuous_im.comp ((shellCont e).mul (continuous_star.comp (shellCont (below e))))
    exact (c.tendsto g).eventually (lt_mem_nhds p)
  obtain ⟨i,j,k⟩ := atPair a b y F 0
  have left := l leftE (by unfold x;rw [j];simp [circleZ,Real.sqrt_sq pa.le,pa])
  have right := l rightE (by unfold x;rw [k];simp [circleZ,pb])
  filter_upwards [left,right,XP.pin g (fun z => z.state F4) (shellCont F4)
    (fun z => z.agrees.1 F4)] with z zl zr p
  have sz : Sparse z.state := by
    intro w hw
    exact norm_eq_zero.mp (by rw [z.agrees.1,sparsePair _ _ _ _ _ w hw,norm_zero])
  have m (e : Wave) : ‖ratio z.state e‖=‖ratio x e‖ := by
    simp only [ratio,norm_mul,Complex.norm_conj,z.agrees.1,x]
  have z1 : ‖ratio z.state leftE‖^2=a^2 := by
    rw [m];unfold x;rw [j];exact normZ (by simp [sq_nonneg])
  have z2 : ‖ratio z.state rightE‖^2=b^2 := by
    rw [m];unfold x;rw [k];exact normZ (by simpa using pb.le)
  have fz : z.state F4=⟨F,1⟩ := (p z.agrees.2.1).trans i
  have e := z.agrees.2.2.1
  change (adv z.state F4).re=(adv (pairField a b y F 0) F4).re at e
  rw [(twoEdges z.init.1 sz).2,(twoEdges h.1 (sparsePair _ _ _ _ _)).2,j,k] at e
  simp only [circleZ] at e
  have w : (ratio z.state rightE).re=y-3*(ratio z.state leftE).re := by linarith
  exact delta hk pa z.init.1 sz fz (recoverZ z1 zl) ((recoverZ z2 zr).trans (congrArg (circleZ b) w))
end XR
end

-- Source module PathX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {a b y F : ℝ}
theorem pathLip (hk : 4 ≤ K) (m : ℕ) (pa : 0<a) (pb : 0<b^2-y^2) (F : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      Sob m (C*|t|) (pairField a b y F t-pairField a b y F 0) := by
  let f := pairField a b y F
  have circ {g : ℝ → ℝ} (h : DifferentiableAt ℝ g 0) {r : ℝ} (e : 0<r^2-g 0^2) :
      DifferentiableAt ℝ (fun t => circleZ r (g t)) 0 := by
    have d := ((differentiableAt_const (r^2)).sub (h.pow 2)).sqrt e.ne'
    have h' : (fun t => circleZ r (g t)) =
        fun t => (g t:ℂ)+ (Real.sqrt (r^2-g t^2):ℂ)*Complex.I := by
      funext t; apply Complex.ext <;> simp [circleZ]
    rw [h']
    exact (Complex.ofRealCLM.differentiableAt.comp _ h).add
      ((Complex.ofRealCLM.differentiableAt.comp _ d).mul_const _)
  have l := circ (g:=fun t => t) differentiableAt_id (r:=a) (by simpa using sq_pos_of_pos pa)
  have r := circ (g:=fun t => y-3*t) (by fun_prop) (r:=b) (by simpa using pb)
  have H (p : Wave) : ∃ c : ℝ, 0<c ∧ ∀ᶠ t in 𝓝 (0:ℝ), ‖f t p-f 0 p‖ ≤ c*|t| := by
    have e : DifferentiableAt ℝ (fun t => f t p) 0 := by
      unfold f pairField
      split_ifs <;> first | exact l | exact r | exact l.star | exact r.star | exact differentiableAt_const _
    obtain ⟨c,p,h⟩ := e.isBigO_sub.exists_pos
    exact ⟨c,p,by simpa only [Real.norm_eq_abs,sub_zero] using h.bound⟩
  choose c u E using H
  let D := ∑ p ∈ Box K, (c p*W m p)^2
  have N : 0≤D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt D+1,by positivity,?_⟩
  filter_upwards [(eventually_all_finite (Box K).finite_toSet
    (p:=fun p t => ‖f t p-f 0 p‖ ≤ c p*|t|)).mpr (fun p _ => E p)] with t ht
  apply finiteSob (K:=K) _ (by positivity)
  · calc
      _ ≤ ∑ p ∈ Box K, (c p*W m p)^2*|t|^2 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [← mul_pow,mul_right_comm (c p)]
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (wp m p).le)
          (mul_le_mul_of_nonneg_right (ht p hp) (wp m p).le) _
      _ ≤ _ := by
        rw [← Finset.sum_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (show D ≤ (Real.sqrt D + 1)^2 by
          nlinarith [Real.sq_sqrt N,Real.sqrt_nonneg D]) (sq_nonneg _)
  · intro p hp
    simp [ (initPair hk a b y F t).2.2 p hp,(initPair hk a b y F 0).2.2 p hp]
theorem boundT (_hk : 4 ≤ K) (a b y F : ℝ) {J : Finset Key} (z : Shell K J (pairField a b y F 0))
    {d : ℝ} (h : Sob m d (z.state-pairField a b y F 0)) :
    |(ratio z.state leftE).re| ≤
      (‖pairField a b y F 0 (below leftE)‖+‖pairField a b y F 0 leftE‖+1)*d := by
  let x := pairField a b y F 0
  have u (p : Wave) : ‖z.state p-x p‖ ≤ d :=
    (le_mul_of_one_le_right (norm_nonneg _) (w1 m p)).trans (h.le p)
  have w : (ratio x leftE).re=0 := by unfold x;rw [(atPair _ _ _ _ _).2.1];rfl
  have H := h.pos
  have e : ratio z.state leftE-ratio x leftE =
      (z.state leftE-x leftE)*conj (z.state (below leftE)) +
      x leftE*conj (z.state (below leftE)-x (below leftE)) := by
    rw [map_sub];unfold ratio;ring
  have b1 := Complex.abs_re_le_norm (ratio z.state leftE-ratio x leftE)
  rw [Complex.sub_re,w,sub_zero,e] at b1
  refine b1.trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,z.agrees.1]
  exact (add_le_add (mul_le_mul_of_nonneg_right (u _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (u _) (norm_nonneg _))).trans (by unfold x;linarith)
end XR
end

-- Source module InstanceX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem viaWidth (hv : 0 < ν) (hm : 12 ≤ m) (hx : Initial K x) (J : Finset Key) (r : ℝ)
    (bounds : ∀ w : ℝ → ℝ, (∀ t, IsGreatest {z | Ach K m J x t z} (w t)) → Rate w r) :
    ForecastRate K m ν J x r := by
  obtain ⟨w,mx,z⟩ := widthLaw hx m J
  obtain ⟨l,L,hl,hL,R⟩ := bounds w mx
  have I : ∀ᶠ t in small, ∀ z ∈ Icc 0 (w t), Ach K m J x t z := by
    rcases z with z|⟨_,_,_,_,_,f⟩
    · obtain ⟨t,⟨e,j⟩,p⟩ := ((z.and R).and (show ∀ᶠ t in small, 0<t from self_mem_nhdsWithin)).exists
      exact False.elim ((show 0<l*t^r by positivity).not_ge (j.1.trans_eq e))
    exact f
  obtain ⟨Y,q,s,p,H⟩ := priceModel hv hm hx J
  obtain ⟨t,t0,B⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (R.and I)
  let c := toll gainF (2*ν) l
  have hc : 0 < c := by unfold c toll gain; positivity
  refine ⟨1/c,Three.overhead L gainF (2*ν),min t s,
    by positivity,?_,lt_min t0 p,?_⟩
  · unfold Three.overhead gainF
    positivity
  intro d h hd ld hh lh
  obtain ⟨E,M⟩ := H d h hd (ld.trans (min_le_right _ _)) hh (lh.trans (min_le_right _ _))
  obtain ⟨⟨low,up⟩,span⟩ := B (show d ∈ Ioc 0 t from ⟨hd,ld.trans (min_le_left _ _)⟩)
  have pd : 0 < d^r := by positivity
  have A (y : Shell K J x) (hy : y ∈ inside m d) :
      (jet ν y).1 = (jet ν (base J hx)).1 ∧
      |(jet ν y).2-(jet ν (base J hx)).2| ≤ L*d^r := by
    obtain ⟨i,g⟩ := jetDelta hm ν hx y
    refine ⟨i,?_⟩
    rw [g]
    exact ((mx d).2 (reached y hy)).trans up
  obtain ⟨k,ku,cover⟩ := oneUp hh pd hL E A
  have someBook : ∃ k, admitsAt K m ν J x d h k := ⟨k,(M k).mpr cover⟩
  refine ⟨Nat.find someBook,⟨Nat.find_spec someBook,fun _ e => Nat.find_min' someBook e⟩,?_,
    (Nat.cast_le.mpr (Nat.find_min' someBook ((M k).mpr cover))).trans ku⟩
  rw [one_div,inv_mul_le_iff₀ hc]
  apply distanceDown (center:=base J hx) (by positivity) hh pd hl E _ ((M _).mp (Nat.find_spec someBook))
  intro u hu
  have le : l*u ≤ w d := le_trans (mul_le_mul_of_nonneg_left
    (show u ≤ d^r by linarith [hu.2]) hl.le) low
  obtain (⟨e,_⟩|⟨v,hv',e⟩) := span (l*u) ⟨mul_nonneg hl.le hu.1,le⟩
  · exact (e.asymm hd).elim
  let y : Shell K J x := ⟨wire v,hv'.1,hv'.2.1⟩
  refine ⟨y,hv'.2.2,?_⟩
  rw [abs_sub_comm,(jetDelta hm ν hx y).2]
  exact e
variable {a b y F : ℝ}
theorem powerControl {f : ℝ → ℝ} {n : ℕ} (p : 0<n) (z : f 0=0) {c : ℝ} (nc : c ≠ 0)
    (lim : Tendsto (fun t => f t/t^n) (𝓝[≠] (0:ℝ)) (𝓝 c)) :
    ∀ᶠ t in 𝓝 (0:ℝ), |c|/2*|t|^n ≤ |f t| ∧ |f t| ≤ (|c|+1)*|t|^n := by
  have pos := abs_pos.mpr nc
  have i : ∀ᶠ t in 𝓝[≠] (0:ℝ), |c|/2*|t|^n ≤ |f t| ∧ |f t| ≤ (|c|+1)*|t|^n := by
    filter_upwards [lim.abs.eventually (Ioo_mem_nhds (show |c|/2 < |c| by linarith)
      (show |c| < |c|+1 by linarith)),self_mem_nhdsWithin] with t ht (h : t≠0)
    simp only [abs_div,abs_pow] at ht
    exact ⟨((lt_div_iff₀ (by positivity)).mp ht.1).le,((div_lt_iff₀ (by positivity)).mp ht.2).le⟩
  rw [eventually_nhdsWithin_iff] at i
  filter_upwards [i] with t ht
  by_cases e : t=0
  · simp [e,z,zero_pow p.ne']
  exact ht e
theorem realizeRate (hv : 0 < ν) (hm : 12 ≤ m) (hk : 4 ≤ K)
    (pa : 0<a) (pb : 0<b^2-y^2) {n : ℕ} (p : 0<n) {c : ℝ} (nc : c ≠ 0)
    (lim : Tendsto (fun t => changeR a b y F t/t^n) (𝓝[≠] (0:ℝ)) (𝓝 c)) :
    ForecastRate K m ν ∅ (pairField a b y F 0) n := by
  let f := pairField a b y F
  let h := initPair hk a b y F 0
  apply viaWidth hv hm h
  intro w mx
  have E := powerControl p (show changeR a b y F 0=0 by
    simp [changeR,Real.sqrt_sq pa.le]) nc lim
  obtain ⟨C,hC,H⟩ := pathLip hk m pa pb F
  let M := ‖f 0 (below leftE)‖+‖f 0 leftE‖+1
  have hM : 0<M := by unfold M;positivity
  have pc := abs_pos.mpr nc
  refine ⟨|c|/2*(1/C)^n,(|c|+1)*M^n,by positivity,by positivity,?_⟩
  have t0 : Tendsto (fun d : ℝ => d/C) small (𝓝 0) := by
    simpa [Pi.div_def] using ((continuous_id.div_const C).tendsto (0:ℝ)).mono_left
      (show small ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨r,r0,A⟩ := Metric.eventually_nhds_iff.mp (chart hk pa pb F ∅)
  obtain ⟨s,s0,B⟩ := Metric.eventually_nhds_iff.mp E
  filter_upwards [t0.eventually (H.and ((pairLocal hk pa pb F).and E)),
    Ioo_mem_nhdsGT (show 0<min r (s/M) by positivity)] with d dH hd
  have pd : 0<d := hd.1
  have t : 0<d/C := by positivity
  have j : C*|d/C|=d := by rw [abs_of_pos t];field_simp
  have l := dH.1
  rw [j] at l
  let y0 : Shell K ∅ (f 0) := ⟨f (d/C),initPair hk a b y F (d/C),by simpa only [Finset.coe_empty] using dH.2.1⟩
  rw [Real.rpow_natCast]
  constructor
  · have g := (mx d).2 (reached y0 (m:=m) (d:=d) l)
    have de := delta hk pa y0.init.1 (sparsePair _ _ _ _ _) (atPair a b y F (d/C)).1
      (atPair a b y F (d/C)).2.1 (atPair a b y F (d/C)).2.2
    rw [de] at g
    rw [mul_assoc,←mul_pow,one_div,inv_mul_eq_div,←abs_of_pos t]
    exact dH.2.2.1.trans g
  · rcases (mx d).1 with ⟨l,_⟩|⟨v,hv',e⟩
    · exact (l.asymm pd).elim
    let z : Shell K ∅ (f 0) := ⟨wire v,hv'.1,hv'.2.1⟩
    have eq := A ((shellNear z h (m:=m) hv'.2.2).trans_lt (hd.2.trans_le (min_le_left _ _)))
    have q : |(ratio z.state leftE).re| ≤ M*d := boundT hk a b y F z (m:=m) hv'.2.2
    have u := B (y:=(ratio z.state leftE).re) (by
      rw [Real.dist_eq,sub_zero]
      exact q.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ hM).mp (hd.2.trans_le (min_le_right _ _))))
    rw [←e]
    change |rawT z.state-rawT (f 0)| ≤ _
    rw [eq,mul_assoc,←mul_pow]
    exact u.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) q _) (by positivity))
theorem cubicPDE (hv : 0 < ν) (hm : 12 ≤ m) (hk : 4 ≤ K) :
    ForecastRate K m ν ∅ (pairField (112/75) (5/4) (3/4) (3/32) 0) 3 := by
  simpa using realizeRate hv hm hk (by norm_num) (by norm_num) (by decide) (by norm_num) cubic
theorem quarticPDE (hv : 0 < ν) (hm : 12 ≤ m) (hk : 4 ≤ K) :
    ForecastRate K m ν ∅ (pairField (7/3) 1 0 0 0) 4 := by
  simpa using realizeRate hv hm hk (by norm_num) (by norm_num) (by decide) (by norm_num) quartic
end XR
end

-- Source module UniqueX
noncomputable section
namespace XR
open FiveProjection Set Filter Topology
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
variable {I B : Type} {P Q : (I → ℝ) → Prop}
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code
open scoped ComplexConjugate
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem rateCompare {r s : ℝ} (p : ForecastRate K m ν J x r)
    (q : ExactOne K m ν J x ∨ ForecastRate K m ν J x s) : s ≤ r := by
  obtain ⟨l,_,u,a,_,b,f⟩ := p
  have E : ∃ L v : ℝ, 0<L ∧ 0<v ∧ ∀ d h : ℝ, 0<d → d≤v → 0<h → h≤v →
      ∀ k : ℕ, IsLeast {k | admitsAt K m ν J x d h k} k → (k:ℝ) ≤ L*(1+d^s/h) := by
    rcases q with ⟨v,hv,g⟩|⟨_,L,v,_,hL,hv,g⟩
    · refine ⟨1,v,one_pos,hv,fun d h pd ld ph lh k hk => ?_⟩
      rw [hk.unique (g d h pd ld ph lh),Nat.cast_one,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨L,v,hL,hv,fun d h pd ld ph lh k hk => ?_⟩
    obtain ⟨j,hj,_,le⟩ := g d h pd ld ph lh
    rwa [hk.unique hj]
  obtain ⟨L,v,t,z,g⟩ := E
  by_contra! e
  have c := Real.continuousAt_rpow_const 0 (s-r) (.inr (by linarith))
  have neigh : ∀ᶠ d in 𝓝 (0:ℝ), d^(s-r)<l/(2*L) :=
    c.eventually (gt_mem_nhds (by rw [Real.zero_rpow (by linarith : s-r ≠ 0)];positivity :
      (0:ℝ)^(s-r)<l/(2*L)))
  obtain ⟨d,h1,h2⟩ := ((show ∀ᶠ d in small, d ∈ Ioc 0 (min u v) from Ioc_mem_nhdsGT (lt_min b z)).and
    (eventually_nhdsWithin_of_eventually_nhds neigh)).exists
  have pd := h1.1
  let h := min d (d^s)
  have ph : 0<h := lt_min pd (by positivity)
  have hh : h≤min u v := le_trans (min_le_left _ _) h1.2
  obtain ⟨k,hk,A,_⟩ := f d h pd (h1.2.trans (min_le_left _ _)) ph (hh.trans (min_le_left _ _))
  have B := A.trans (g d h pd (h1.2.trans (min_le_right _ _)) ph (hh.trans (min_le_right _ _)) k hk)
  rw [Real.rpow_sub pd] at h2
  have i := (div_lt_div_iff₀ (by positivity : 0<d^r) (by positivity : 0<2*L)).mp h2
  have j := mul_le_mul_of_nonneg_left (show h≤d^s from min_le_right _ _) t.le
  field_simp at B
  nlinarith
theorem uniqueRate {r s : ℝ} (p : ForecastRate K m ν J x r)
    (q : ForecastRate K m ν J x s) : r = s :=
  le_antisymm (rateCompare q (.inr p)) (rateCompare p (.inr q))
theorem disjointRate {r : ℝ} (p : ForecastRate K m ν J x r) : ¬ExactOne K m ν J x := by
  intro q
  have t := rateCompare (s:=r+1) p (.inl q)
  linarith
end XR
end
