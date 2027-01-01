module

public import FiveGeometry
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

-- Source module ConeOrder
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem localBound {f : E → F} (a : AnalyticAt ℝ f 0) (z : f 0=0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ u in 𝓝 0, ‖f u‖ ≤ C*‖u‖ := by
  obtain ⟨C,c,h⟩ := a.differentiableAt.isBigO_sub.exists_pos
  exact ⟨C,c,by simpa only [z,sub_zero] using h.bound⟩

theorem coneOrder (f : E → ℝ) (C : E → Prop)
    (sc : ∀ t : ℝ, ∀ v, C v → C (t • v))
    (hf : AnalyticAt ℝ f 0) (z : f 0=0) :
    (∀ᶠ v in 𝓝 0, C v → f v=0) ∨ ∃ (n : ℕ) (v : E) (c B : ℝ), 0<n ∧ C v ∧ c≠0 ∧ 0<B ∧
      Sharp.Jet n (fun t : ℝ => f (t • v)) c ∧ (∀ᶠ u in 𝓝 0, C u → |f u| ≤ B*‖u‖^n) := by
  obtain ⟨p,h⟩ := hf
  let P := fun n : ℕ => ∃ v, C v ∧ p n (fun _ => v)≠0
  by_cases e : ∃ n, P n
  · right
    let n := Nat.find e
    obtain ⟨v,V,w⟩ := Nat.find_spec e
    have low (u : E) (hu : C u) : p.partialSum n u=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_contra g
      exact Nat.find_min e (Finset.mem_range.mp hi) ⟨u,hu,g⟩
    have hn : 0<n := by
      by_contra! a
      have g : Nat.find e=0 := Nat.eq_zero_of_le_zero a
      rw [g,h.coeff_zero,z] at w
      exact w rfl
    obtain ⟨B,b,U⟩ := (h.isBigO_sub_partialSum_pow n).exists_pos
    refine ⟨n,v,_,B,hn,V,w,b,?_,?_⟩
    · obtain ⟨M,_,D⟩ := (h.isBigO_sub_partialSum_pow (n+1)).exists_pos
      have H : Tendsto (fun t : ℝ => t • v) small (𝓝 0) := by
        simpa using smallId.smul_const v
      have Z : Sharp.Jet n (fun t : ℝ => f (t • v)-t^n*(p n (fun _ => v))) 0 := by
        have J : Sharp.Jet (n+1) (fun t : ℝ => t^(n+1)) 1 := by
          unfold Sharp.Jet
          apply tendsto_const_nhds.congr'
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
          simp [ht.ne']
        apply ((J.scale (M*‖v‖^(n+1))).lower (by omega : n<n+1)).bound
        filter_upwards [H.eventually D.bound,self_mem_nhdsWithin] with t ht (ht' : 0<t)
        have A := low (t • v) (sc t v V)
        unfold FormalMultilinearSeries.partialSum at A ht
        rw [Finset.sum_range_succ,A,zero_add,zero_add,(p n).map_smul_univ (fun _ => t) (fun _ => v)] at ht
        simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul,Real.norm_eq_abs,
          norm_smul,abs_of_pos ht',abs_pow,abs_norm,mul_pow,abs_mul] at ht
        convert ht using 1
        ring
      have J : Sharp.Jet n (fun t : ℝ => t^n*(p n (fun _ => v))) (p n (fun _ => v)) := by
        unfold Sharp.Jet
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
        field_simp
      simpa using Z.add J
    filter_upwards [U.bound] with u hu cu
    simpa [low u cu] using hu
  left
  filter_upwards [h.eventually_hasSum] with u hu cu
  have E' (i : ℕ) : p i (fun _ => u)=0 := by
    by_contra a
    exact e ⟨i,u,cu,a⟩
  simpa only [E',zero_add] using hu.unique (show HasSum (fun i => p i (fun _ => u)) 0 by
    simp [E',hasSum_zero])

end Exact
end

-- Source module ForcedRows
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

def grid (K : ℕ) := Finset.Icc (1:ℤ) K ×ˢ Finset.Icc (4-(K:ℤ)) K
theorem ends {e : Wave} (he : e ∈ grid K) :
    0 < e.1 ∧ e ∈ hole K ∧ below e ∈ hole K := by
  simp [grid,Finset.mem_product,hole,coords,below,F4,force,Prod.ext_iff] at *
  omega
theorem incPair {e : Wave} {u : NS.Field} (he : 0 < e.1) (ru : RealField u) :
    (∑ p ∈ pairE e, term u F4 p).re = injEdge e * (ratio u e).re := by
  have hn : e ≠ -below e := by
    simp only [ne_eq,Prod.ext_iff,below,Prod.fst_neg,Prod.snd_neg] at *;omega
  have sub : F4-e = -below e := by ext <;> simp [F4,force,below]
  have plus : F4 - -below e = e := by ext <;> simp [F4,force,below]
  have fl : det (-below e) e = -det e (-below e) := by simp [det];ring
  rw [pairE,Finset.sum_insert (by simpa using hn),Finset.sum_singleton]
  simp only [NS.term,sub,plus,ru (below e),mul_comm (conj (u (below e))) (u e),
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,injEdge,kernel,fl,eneg,ratio]
  ring


theorem sumGrid (hx : Initial K x) :
    (adv x F4).re=∑ e ∈ grid K, injEdge e*(ratio x e).re := by
  have B : (grid K : Set Wave).PairwiseDisjoint pairE := by
    intro e he d hd ne
    have a := (ends he).1
    have b := (ends hd).1
    change Disjoint (pairE e) (pairE d)
    simp only [Finset.disjoint_left,pairE,Finset.mem_insert,Finset.mem_singleton,
      ne_eq,Prod.ext_iff,below,Prod.fst_neg,Prod.snd_neg] at *
    intro p
    omega
  rw [adv,tsum_eq_sum (s:=(grid K).biUnion pairE) _,Finset.sum_biUnion B,Complex.re_sum]
  · exact Finset.sum_congr rfl fun e he => incPair (ends he).1 hx.1
  intro p h
  by_cases a : p ∈ band K
  · by_cases b : F4-p ∈ band K
    · by_cases t : p.1=0
      · simp [NS.term,kernel,det,t,F4,force]
      exfalso
      apply h
      rw [Finset.mem_biUnion]
      simp only [band,mem_ofPred_eq,F4,force,Prod.fst_sub,Prod.snd_sub] at a b
      rcases lt_or_gt_of_ne t with l|l
      · refine ⟨F4-p,?_,?_⟩
        · simp [grid,F4,force];omega
        · simp [pairE,below,F4,force,Prod.ext_iff]
      exact ⟨p,by simp [grid];omega,by simp [pairE]⟩
    simp [NS.term,hx.2.2 _ b]
  simp [NS.term,hx.2.2 _ a]

abbrev Ph (K : ℕ) := XP.D K
def jump (K : ℕ) (e : Wave) : Ph K →ₗ[ℝ] ℝ := get (hole K) e-get (hole K) (below e)
def step (K : ℕ) (e : Wave) : Ph K :=
  fun i => if i.val.1=e.1 ∧ e.2 ≤ i.val.2 ∧ (i.val.2-e.2)%4=0 then 1 else 0
theorem dual {d e : Wave} (hd : d ∈ grid K) :
    jump K d (step K e)=if d=e then 1 else 0 := by
  rw [jump,LinearMap.sub_apply,atPos (ends hd).2.1,atPos (ends hd).2.2]
  let P (p : Wave) := p.1=e.1 ∧ e.2 ≤ p.2 ∧ (p.2-e.2)%4=0
  change (if P d then (1:ℝ) else 0)-(if P (below d) then 1 else 0)=_
  by_cases a : P d <;> by_cases b : P (below d) <;>
    simp only [a,b,ite_true,ite_false] <;> split <;> first | ring1 | (simp only [P,below,ne_eq,Prod.ext_iff] at *;omega)
def rot (x : NS.Field) (v : Ph K) : NS.Field := fun p => turnP (angle v p)*x p
theorem rotInit (hx : Initial K x) (v : Ph K) : Initial K (rot x v) := by
  exact ⟨fun p => by simp [rot,hx.1 p,oddA,turnNeg],by simp [rot,hx.2.1],
    fun p hp => by simp [rot,hx.2.2 p hp]⟩
@[simp] theorem rotZero (x : NS.Field) : rot x (0 : Ph K) = x := by ext1;simp [rot,angle]
def forcePacket (K : ℕ) (x : NS.Field) : Packet (Ph K) Wave :=
  ⟨grid K,jump K,fun e => injEdge e*(ratio x e).re,fun e => -(injEdge e*(ratio x e).im)⟩
theorem forced (hx : Initial K x) (v : Ph K) :
    (adv (rot x v) F4).re=(forcePacket K x).eval v := by
  rw [sumGrid (rotInit hx v)]
  apply Finset.sum_congr rfl
  intro e _
  have E : ratio (rot x v) e=turnP (jump K e v)*ratio x e := by
    simp only [ratio,rot,angle,map_mul,←turnNeg,jump,LinearMap.sub_apply]
    rw [sub_eq_add_neg,turnAdd]
    ring
  rw [E]
  simp only [forcePacket,turnP,Complex.exp_ofReal_mul_I,Complex.add_re,Complex.add_im,
     Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

end Exact
end

-- Source module Flatten
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}


def formL (K : ℕ) (e : Wave) := (jump K e).toContinuousLinearMap
theorem linA (l : Ph K →ₗ[ℝ] ℝ) : AnalyticAt ℝ l 0 := l.toContinuousLinearMap.analyticAt 0
def H (K : ℕ) (x : NS.Field) (v : Ph K) := (forcePacket K x).eval v-(forcePacket K x).m0
def L (K : ℕ) (x : NS.Field) := ∑ e ∈ grid K, (forcePacket K x).b e • formL K e

@[simp] theorem Hz (x : NS.Field) : H K x 0=0 := by simp [H,Packet.eval,Packet.m0]
theorem hDer (K : ℕ) (x : NS.Field) :
    AnalyticAt ℝ (H K x) 0 ∧ HasFDerivAt (H K x) (L K x) 0 := by
  let p := forcePacket K x
  have E : AnalyticAt ℝ p.eval 0 := by
    apply Finset.analyticAt_fun_sum
    intro i _
    have a := linA (p.χ i)
    exact (analyticAt_const.mul (Real.analyticAt_cos.comp a)).add
      (analyticAt_const.mul (Real.analyticAt_sin.comp a))
  have D : HasFDerivAt p.eval (L K x) 0 := by
    unfold L Packet.eval
    apply HasFDerivAt.fun_sum
    intro i _
    have a : HasFDerivAt (p.χ i) (formL K i) 0 := (formL K i).hasFDerivAt
    simpa [smul_eq_mul] using! (a.cos.const_smul (p.c i)).add (a.sin.const_smul (p.b i))
  exact ⟨E.sub analyticAt_const,D.sub_const _⟩

def bend (v : Ph K) := v + ∑ e ∈ grid K, (2*Real.sin (jump K e v/2)-jump K e v) • step K e
@[simp] theorem bendZ : bend (0 : Ph K)=0 := by simp [bend]
theorem bendE {d : Wave} (hd : d ∈ grid K) (v : Ph K) :
    jump K d (bend v) = 2*Real.sin (jump K d v/2) := by
  simp only [bend,map_add,map_sum,map_smul,dual hd,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,hd,ite_true]
  ring

theorem bendDer (K : ℕ) :
    AnalyticAt ℝ (@bend K) 0 ∧ HasFDerivAt (@bend K) (ContinuousLinearMap.id ℝ (Ph K)) 0 := by
  constructor
  · apply analyticAt_id.add
    apply Finset.analyticAt_fun_sum
    intro i _
    have a := linA (jump K i)
    have b : AnalyticAt ℝ (fun v => jump K i v / 2) 0 := by simpa [div_eq_mul_inv] using! a.mul (analyticAt_const (v:=(2:ℝ)⁻¹))
    exact ((analyticAt_const.mul (Real.analyticAt_sin.comp b)).sub a).smul analyticAt_const
  have E (i : Wave) : HasFDerivAt (fun v : Ph K =>
      (2*Real.sin (jump K i v/2)-jump K i v) • step K i)
      (0 : Ph K →L[ℝ] Ph K) 0 := by
    have d : HasFDerivAt (jump K i) (formL K i) 0 := (formL K i).hasFDerivAt
    have s := ((((d.const_smul (2:ℝ)⁻¹).sin).const_smul (2:ℝ)).sub d).smul_const (step K i)
    simpa [smul_eq_mul,div_eq_inv_mul,smul_smul,Pi.smul_def,Pi.sub_def] using! s
  have D := (hasFDerivAt_id (𝕜:=ℝ) (0 : Ph K)).add
    (HasFDerivAt.fun_sum (u:=grid K) (fun i _ => E i))
  simpa [bend] using! D

theorem coneMap (K : ℕ) (x : NS.Field) : ∃ (f : Ph K → Ph K) (C : Ph K → Prop),
    f 0=0 ∧ AnalyticAt ℝ f 0 ∧ HasFDerivAt f (ContinuousLinearMap.id ℝ (Ph K)) 0 ∧
    (∀ t : ℝ, ∀ v, C v → C (t • v)) ∧ ∀ v, H K x v=0 ↔ C (f v) := by
  let p := forcePacket K x
  by_cases a : ∃ i ∈ grid K, p.b i≠0
  · obtain ⟨i,hi,b⟩ := a
    let n := (p.b i)⁻¹ • step K i
    have N : L K x n=1 := by
      rw [show n=(p.b i)⁻¹ • step K i from rfl,map_smul,smul_eq_mul]
      simp [L,formL]
      rw [Finset.sum_eq_single_of_mem i hi]
      · simpa [formL,dual hi] using inv_mul_cancel₀ b
      intro j hj ne
      simp [dual hj,ne]
    refine ⟨fun v => v+(H K x v-L K x v) • n, fun v => L K x v=0,by simp,
      analyticAt_id.add (((hDer K x).1.sub ((L K x).analyticAt 0)).smul analyticAt_const),?_,?_,?_⟩
    · have h := (hasFDerivAt_id (𝕜:=ℝ) (0 : Ph K)).add
        (((hDer K x).2.sub ((L K x).hasFDerivAt)).smul_const n)
      simpa using! h
    · intro t v hv; simp [hv]
    intro v;simp [N]
  push Not at a
  refine ⟨bend,fun v => (∑ e ∈ grid K, p.c e*(jump K e v)^2)=0,bendZ,(bendDer K).1,(bendDer K).2,?_,?_⟩
  · intro t v hv
    simp only [map_smul,smul_eq_mul,mul_pow]
    simp_rw [mul_left_comm (p.c _) (t^2),← Finset.mul_sum,hv,mul_zero]
  intro v
  have A : (∑ e ∈ grid K, p.c e*(jump K e (bend v))^2) = -2*H K x v := by
    change _ = -2*(p.eval v-p.m0)
    unfold Packet.eval Packet.m0
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [a i hi,bendE hi]
    change _ = -2*(p.c i*Real.cos (jump K i v)+0*Real.sin (jump K i v)-p.c i)
    have D := Real.cos_two_mul' (jump K i v/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at D
    rw [D];simp only [mul_pow,Real.sin_sq]
    ring
  dsimp only
  rw [A]
  simp

end Exact
end

-- Source module Physical
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}


def change (K : ℕ) (x : NS.Field) (v : Ph K) := rawT (rot x v)-rawT x

theorem rotAnalytic (x : NS.Field) (p : Wave) :
    AnalyticAt ℝ (fun v : Ph K => rot x v p) 0 := by
  have a := linA (K:=K) (get (hole K) p)
  have C := (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_cos.comp a)
  have S := (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_sin.comp a)
  simp only [rot,angle,turnP,Complex.exp_ofReal_mul_I]
  exact (C.add (S.mul analyticAt_const)).mul analyticAt_const

theorem changeA (hx : Initial K x) : AnalyticAt ℝ (change K x) 0 := by
  have T (v : Ph K) : rawT (rot x v) =
      ∑ a ∈ Box K ×ˢ Box K, coeff a*Link.prod (rot x v) a := by
    simpa only [retrieve (rotInit hx v).2.2] using rawSum (read K (rot x v))
  unfold change
  simp only [T]
  apply AnalyticAt.sub _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp
    (((rotAnalytic x i.1).mul (rotAnalytic x i.2)).mul (rotAnalytic x (-(i.1+i.2)))))

theorem rotCost (hx : Initial K x) (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t : Ph K in 𝓝 0, Sob m (C*‖t‖) (rot x t-x) := by
  let f := fun t : Ph K => rot x t
  have H (p : Wave) : ∃ c : ℝ, 0<c ∧ ∀ᶠ t in 𝓝 0, ‖f t p-f 0 p‖ ≤ c*‖t‖ := by
    obtain ⟨c,p,h⟩ := (rotAnalytic (K:=K) x p).differentiableAt.isBigO_sub.exists_pos
    exact ⟨c,p,by simpa only [sub_zero] using h.bound⟩
  choose c u E using H
  let D := ∑ p ∈ Box K, (c p*W m p)^2
  have N : 0≤D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt D+1,by positivity,?_⟩
  filter_upwards [(eventually_all_finite (Box K).finite_toSet
    (p:=fun p t => ‖f t p-f 0 p‖ ≤ c p*‖t‖)).mpr (fun p _ => E p)] with t ht
  change Sob m _ (f t-x)
  rw [←show f 0=x from rotZero x]
  apply finiteSob (K:=K) _ (by positivity)
  · calc
      _ ≤ ∑ p ∈ Box K, (c p*W m p)^2*‖t‖^2 := by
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
    simp only [Pi.sub_apply,f,(rotInit hx t).2.2 p hp,(rotInit hx 0).2.2 p hp,sub_zero]

theorem rotMatch (hx : Initial K x) (v : Ph K) :
    Match ∅ (rot x v) x ↔ H K x v=0 := by
  have R : rot x v F4=x F4 := by
    have a : ¬has (hole K) F4 := by simp [holeMem]
    simp only [has,not_or] at a
    simp [rot,angle,XP.get,a.1,a.2]
  have z : (adv x F4).re=(forcePacket K x).m0 := by
    simpa [Packet.eval,Packet.m0] using forced hx (0 : Ph K)
  simp only [Match,H,forced hx,z,sub_eq_zero,R]
  simp only [rot,norm_mul,turnP,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp

abbrev Y (K : ℕ) (x : NS.Field) := Shell K ∅ x
def lift (y : Y K x) := liftP y (hole K)
@[simp] theorem liftZero (hx : Initial K x) : lift (base ∅ hx)=0 := by
  ext i
  simp [lift,liftP,base]
theorem liftSmall (hx : Initial K x) : Tendsto (fun y : Y K x => lift y) (𝓝 (base ∅ hx)) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases z : x i=0
  · simp [lift,liftP,z]
  have t : Tendsto (fun y : Y K x => y.state i / x i) (𝓝 (base ∅ hx)) (𝓝 1) := by
    have a := ((shellCont (K:=K) (J:=∅) (x:=x) i).div_const (x i)).tendsto (base ∅ hx)
    simpa only [base,div_self z] using a
  simpa [Function.comp_def,lift,liftP] using
    (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp t

theorem liftBack (hx : Initial K x) :
    ∀ᶠ y in 𝓝 (base ∅ hx), y.state=rot x (lift y) := by
  have F := pin (base ∅ hx) (fun y => y.state F4) (shellCont F4) (fun y => y.agrees.1 _)
  filter_upwards [F] with y hy
  have R : y.state F4=x F4 := hy y.agrees.2.1
  funext p
  by_cases a : has (hole K) p
  · exact rotated y hx (holeSub K) a
  have t := a
  simp only [has,not_or] at t
  simp only [rot,angle,XP.get,dite_eq_right t.1,dite_eq_right t.2,LinearMap.zero_apply,turn0,one_mul]
  rw [holeMem] at a
  by_cases b : p ∈ band K
  · by_cases c : p=0
    · simp [c,hx.2.1,y.init.2.1]
    by_cases d : p=F4
    · exact d ▸ R
    have g : p= -F4 := by by_contra e;exact a ⟨b,c,d,e⟩
    rw [g,y.init.1,hx.1,R]
  rw [hx.2.2 _ b,y.init.2.2 _ b]

end Exact
end

-- Source module LocalModel
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem liftCost (hx : Initial K x) (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ y in 𝓝 (base ∅ hx), ∀ d, Sob m d (y.state-x) → ‖lift y‖ ≤ C*d := by
  let c (i : ↥(hole K)) := Real.pi/2 / ‖x i‖
  let C := (∑ i, c i)+1
  have nc (i) : 0 ≤ c i := by unfold c;positivity
  have pc : 0<C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => nc i) one_pos
  refine ⟨C,pc,?_⟩
  have T := (liftSmall hx).norm
  rw [norm_zero] at T
  filter_upwards [T.eventually (gt_mem_nhds (show (0:ℝ)<Real.pi/2 by positivity))] with y h d s
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg pc.le s.pos)).mpr
  intro i
  have G : |lift y i| ≤ Real.pi/2 := (norm_le_pi_norm (lift y) i).trans (le_of_lt h)
  by_cases z : x i=0
  · simpa [lift,liftP,z] using mul_nonneg pc.le s.pos
  have yp : ‖y.state i-x i‖ ≤ d :=
    (le_mul_of_one_le_right (norm_nonneg _) (w1 m (i:Wave))).trans (s.le i)
  have E : Real.sin (lift y i)=(y.state i/x i).im := by
    simpa [lift,liftP,norm_div,y.agrees.1,div_self (norm_ne_zero_iff.mpr z)] using
      Complex.norm_mul_sin_arg (y.state i/x i)
  have B := Real.mul_abs_le_abs_sin G
  rw [E,show (y.state i/x i).im=((y.state i-x i)/x i).im by
    rw [sub_div,div_self z];simp] at B
  have w := B.trans (Complex.abs_im_le_norm _)
  rw [norm_div] at w
  have ci : c i ≤ C := by
    have := Finset.single_le_sum (f:=c) (fun j _ => nc j) (Finset.mem_univ i)
    unfold C;linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right ci s.pos)
  rw [Real.norm_eq_abs]
  calc
    _ = Real.pi/2*(2/Real.pi*|lift y i|) := by field_simp
    _ ≤ Real.pi/2*(d/‖x i‖) := mul_le_mul_of_nonneg_left
      (w.trans (div_le_div_of_nonneg_right yp (norm_nonneg _))) (by positivity)
    _ = c i*d := by unfold c;ring

theorem inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} (z : f 0=0) (a : AnalyticAt ℝ f 0) (h : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∃ g : E → E, g 0=0 ∧ AnalyticAt ℝ g 0 ∧
     (∀ᶠ v in 𝓝 0, g (f v)=v) ∧ (∀ᶠ v in 𝓝 0, f (g v)=v) := by
  let i := ContinuousLinearEquiv.refl ℝ E
  have d : HasStrictFDerivAt f (i : E →L[ℝ] E) 0 := by
    have r := a.hasStrictFDerivAt
    rw [h.fderiv] at r
    exact r
  let e := d.toOpenPartialHomeomorph f
  have s : 0 ∈ e.source := d.mem_toOpenPartialHomeomorph_source
  have Z : e 0=0 := z
  have G := e.analyticAt_symm' (i:=i) s a h.fderiv
  rw [Z] at G
  have t := e.map_source s
  rw [Z] at t
  exact ⟨e.symm,by simpa only [Z] using e.left_inv s,G,
    (eventually_mem_set.mpr (e.open_source.mem_nhds s)).mono fun _ hv => e.left_inv hv,
    (eventually_mem_set.mpr (e.open_target.mem_nhds t)).mono fun _ hv => e.right_inv hv⟩

structure Model (m : ℕ) (hx : Initial K x) where
  C : Ph K → Prop
  scale : ∀ t : ℝ, ∀ v, C v → C (t • v)
  f : Ph K → ℝ
  zero : f 0=0
  analytic : AnalyticAt ℝ f 0
  constant : (∀ᶠ u in 𝓝 0, C u → f u=0) → ∀ᶠ y in 𝓝 (base ∅ hx), rawT y.state=rawT x
  upper : ∃ A : ℝ, 0<A ∧ ∀ᶠ y in 𝓝 (base ∅ hx), ∀ d, Sob m d (y.state-x) →
    ∃ v, C v ∧ ‖v‖ ≤ A*d ∧ rawT y.state-rawT x=f v
  lower : ∃ A : ℝ, 0<A ∧ ∀ᶠ v in 𝓝 0, C v →
    ∃ y : Y K x, Sob m (A*‖v‖) (y.state-x) ∧ rawT y.state-rawT x=f v

theorem physicalModel (hx : Initial K x) (m : ℕ) : Nonempty (Model m hx) := by
  obtain ⟨f,C,z,a,d,sc,h⟩ := coneMap K x
  obtain ⟨g,Z,G,l,r⟩ := inverse z a d
  have L := liftSmall hx
  have U : Tendsto g (𝓝 0) (𝓝 0) := by simpa [Z] using G.continuousAt.tendsto
  refine ⟨⟨C,sc,change K x ∘ g,by simp [Z,change],(changeA hx).comp_of_eq G Z,?_,?_,?_⟩⟩
  · intro j
    have V : Tendsto f (𝓝 0) (𝓝 0) := by simpa [z] using a.continuousAt.tendsto
    filter_upwards [liftBack hx,L.eventually l,L.eventually (V.eventually j)] with y H' W D
    have M := (rotMatch hx (lift y)).mp (by rw [←H'];simpa only [Finset.coe_empty] using y.agrees)
    have E := D ((h _).mp M)
    simpa only [Function.comp_apply,W,change,← H',sub_eq_zero] using E
  · obtain ⟨A,p,w⟩ := localBound a z
    obtain ⟨B,q,b⟩ := liftCost hx m
    refine ⟨A*B,by positivity,?_⟩
    filter_upwards [liftBack hx,L.eventually l,L.eventually w,b] with y H' W D B' t ht
    have M := (rotMatch hx (lift y)).mp (by rw [←H'];simpa only [Finset.coe_empty] using y.agrees)
    refine ⟨f (lift y),(h _).mp M,D.trans ?_,?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (B' t ht) p.le
    simp only [Function.comp_apply,W,change,← H']
  obtain ⟨A,p,w⟩ := localBound G Z
  obtain ⟨B,q,b⟩ := rotCost hx m
  refine ⟨B*A,by positivity,?_⟩
  filter_upwards [r,w,U.eventually b] with v R W B' c
  have M := (rotMatch hx (g v)).mpr ((h _).mpr (by rwa [R]))
  exact ⟨⟨_,rotInit hx (g v),by simpa only [Finset.coe_empty] using M⟩,Size.mono B' (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left W q.le),rfl⟩

end Exact
end

-- Source module IntegerOrder
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}


def OrderAt (K m : ℕ) (x : NS.Field) (n : ℕ) :=
  0<n ∧ (∃ f c, Sample K m x f ∧ Sharp.Jet n f c ∧ c≠0) ∧
  (∀ w : ℝ → ℝ, (∀ t, IsGreatest {z | Ach K m ∅ x t z} (w t)) → Rate w n)

theorem realizeRay {hx : Initial K x} (M : Model m hx) {v : Ph K} (c : M.C v) :
    Sample K m x (fun t : ℝ => M.f (t • v)) := by
  obtain ⟨A,a,h⟩ := M.lower
  refine ⟨A*‖v‖+1,by positivity,?_⟩
  have H : Tendsto (fun t : ℝ => t • v) small (𝓝 0) := by simpa using smallId.smul_const v
  filter_upwards [H.eventually h,self_mem_nhdsWithin] with t b (p : 0<t)
  obtain ⟨y,d,e⟩ := b (M.scale _ _ c)
  exact ⟨y,Size.mono d (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos p];linarith),e.symm⟩

theorem lowerPower {f : ℝ → ℝ} {a : ℝ} {n : ℕ} (h : Sample K m x f)
    (j : Sharp.Jet n f a) (z : a≠0) (w : ℝ → ℝ)
    (mx : ∀ t, IsGreatest {z | Ach K m ∅ x t z} (w t)) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ t in small, B*t^n ≤ w t := by
  obtain ⟨C,c,g⟩ := h
  have p := abs_pos.mpr z
  refine ⟨|a|/2/C^n,by positivity,?_⟩
  have T : Tendsto (fun t : ℝ => t/C) small small := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using smallId.div_const C,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (t0 : 0<t)
    exact div_pos t0 c
  unfold Sharp.Jet at j
  have A := j.abs.eventually (lt_mem_nhds (show |a|/2 < |a| by linarith))
  filter_upwards [T.eventually g,T.eventually A,self_mem_nhdsWithin] with t e b (t0 : 0<t)
  obtain ⟨y,d,E⟩ := e
  rw [mul_div_cancel₀ _ c.ne'] at d
  apply le_trans _ ((mx t).2 (reached y d))
  rw [←E]
  rw [abs_div,abs_of_pos (by positivity : 0<(t/C)^n)] at b
  have u := ((lt_div_iff₀ (by positivity)).mp b).le
  convert u using 1
  rw [div_pow];ring

theorem upperPower {hx : Initial K x} (M : Model m hx) {n : ℕ} {B : ℝ} (p : 0<B)
    (h : ∀ᶠ u in 𝓝 0, M.C u → |M.f u| ≤ B*‖u‖^n) (w : ℝ → ℝ)
    (mx : ∀ t, IsGreatest {z | Ach K m ∅ x t z} (w t)) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ t in small, w t ≤ D*t^n := by
  obtain ⟨A,a,g⟩ := M.upper
  obtain ⟨u,hp,hu⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨s,sp,hs⟩ := Metric.mem_nhds_iff.mp g
  refine ⟨B*A^n,by positivity,?_⟩
  filter_upwards [smallId.eventually (gt_mem_nhds sp),smallId.eventually
    (gt_mem_nhds (show 0<u/A by positivity)),self_mem_nhdsWithin] with t ts tu (t0 : 0<t)
  rcases (mx t).1 with ⟨b,_⟩|⟨v,hv,e⟩
  · exact (b.asymm t0).elim
  let y : Y K x := ⟨wire v,hv.1,hv.2.1⟩
  obtain ⟨q,c,d,E⟩ := hs (Metric.mem_ball.mpr ((shellNear y hx (m:=m) hv.2.2).trans_lt ts)) t hv.2.2
  have H := hu (Metric.mem_ball.mpr (show dist q 0<u by
    rw [dist_zero_right];exact d.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ a).mp tu))) c
  rw [←e]
  change |rawT y.state-rawT x| ≤ _
  rw [E,mul_assoc,←mul_pow]
  exact H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d _) p.le)

theorem order (hx : Initial K x) (m : ℕ) :
    (∀ᶠ y in 𝓝 (base ∅ hx), rawT y.state=rawT x) ∨ ∃ n, OrderAt K m x n := by
  obtain ⟨M⟩ := physicalModel hx m
  rcases coneOrder M.f M.C M.scale M.analytic M.zero with h|⟨n,v,c,B,p,V,z,b,j,u⟩
  · exact .inl (M.constant h)
  have f := realizeRay M V
  refine .inr ⟨n,p,⟨_,_,f,j,z⟩,?_⟩
  intro w mx
  obtain ⟨l,a,L⟩ := lowerPower f j z w mx
  obtain ⟨r,d,R⟩ := upperPower M b u w mx
  exact ⟨l,r,a,d,by simpa only [Real.rpow_natCast] using L.and R⟩

theorem integer (hv : 0<ν) (hm : 12≤m) (hx : Initial K x) {r : ℝ}
    (hr : ForecastRate K m ν ∅ x r) : ∃ n : ℕ, 0<n ∧ r=n := by
  rcases order hx m with h|⟨n,p,_,w⟩
  · exact (disjointRate hr (exactNear hv hm hx h)).elim
  exact ⟨n,p,uniqueRate hr (viaWidth hv hm hx ∅ n w)⟩

theorem coverage_of_bound (hv : 0<ν) (hm : 12≤m) (hx : Initial K x)
    (b : ∀ r, ForecastRate K m ν ∅ x r → r≤5) : Coverage K m hx := by
  rcases order hx m with h|⟨n,_,⟨f,c,s,j,z⟩,w⟩
  · exact .inl h
  have H : n≤5 := by exact_mod_cast b n (viaWidth hv hm hx ∅ n w)
  exact .inr (.inl ⟨f,n,c,z,j,.inl ⟨H,s⟩⟩)

end Exact
end

-- Source module Spectra
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {V A I : Type} [AddCommGroup V] [Module ℝ V]

structure Family (V A : Type) [AddCommGroup V] [Module ℝ V] where
  s : Finset A
  χ : A → Form V

def Family.mkP (F : Family V A) (c b : A → ℝ) : Packet V A := ⟨F.s,F.χ,c,b⟩
def Family.Spans (F : Family V A) (f : V → ℝ) := ∃ c b, ∀ v, f v=(F.mkP c b).eval v
variable {F : Family V A} {f g : V → ℝ}
theorem Family.zero (F : Family V A) : F.Spans (fun _ => 0) :=
  ⟨fun _ => 0,fun _ => 0,fun v => by simp [mkP,Packet.eval]⟩
theorem Family.Spans.add (u : F.Spans f) (w : F.Spans g) :
    F.Spans (fun v => f v+g v) := by
  obtain ⟨a,b,t⟩ := u
  obtain ⟨c,d,r⟩ := w
  refine ⟨a+c,b+d,fun v => ?_⟩
  dsimp only
  rw [t,r]
  simp only [mkP,Packet.eval,←Finset.sum_add_distrib,Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem Family.one {a : A} (h : a ∈ F.s) {c b : ℝ}
    (e : ∀ v, f v=c*Real.cos (F.χ a v)+b*Real.sin (F.χ a v)) : F.Spans f := by
  refine ⟨fun i => if i=a then c else 0,fun i => if i=a then b else 0,fun v => ?_⟩
  rw [e,Packet.eval]
  simp only [mkP]
  rw [Finset.sum_eq_single_of_mem a h]
  · simp
  intro j _ ne
  simp [ne]

theorem Family.collect (s : Finset I) (f : I → V → ℝ) (u : ∀ i ∈ s, F.Spans (f i)) :
    F.Spans (fun v => ∑ i ∈ s, f i v) := by
  induction s using Finset.induction_on with
  | empty => simpa using F.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (u i (by simp)).add (ih fun j hj => u j (by simp [hj]))

def num (K : ℕ) (p : Wave) : ℤ := (2*K+1 : ℤ)*p.1+p.2
theorem plusN (K : ℕ) (p q : Wave) : num K (p+q)=num K p+num K q := by simp [num];ring
theorem oppN (K : ℕ) (p : Wave) : num K (-p)= -num K p := by simp [num];ring
theorem numPos {p : Wave} (h : p ∈ hole K) : 0<num K p := by
  have H := holeSub K h
  rw [coords] at H
  unfold num
  rcases H with ⟨a,b,c,d⟩|⟨a,b,c⟩
  · nlinarith
  rw [a];simp;omega
theorem injNum {p q : Wave} (a : p ∈ hole K) (b : q ∈ hole K) (e : num K p=num K q) : p=q := by
  have g (i : Wave) (hi : i ∈ hole K) : -(K:ℤ) ≤ i.2 ∧ i.2 ≤ K := by
    have H := holeSub K hi
    rw [coords] at H;omega
  have u := g p a
  have w := g q b
  unfold num at e
  have r : p.1=q.1 := by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · have h' : p.1+1≤q.1 := by omega
      nlinarith
    · exact h
    · have h' : q.1+1≤p.1 := by omega
      nlinarith
  rw [r] at e
  exact Prod.ext r (by linarith)

def tris (K : ℕ) : Family (Ph K) Key :=
  ⟨((hole K) ×ˢ (hole K)).filter fun a => a.1+a.2 ∈ hole K ∧ num K a.1 < num K a.2,
     row (hole K)⟩
theorem triMem {a : Key} (h : a ∈ (tris K).s) :
    a.1 ∈ hole K ∧ a.2 ∈ hole K ∧ a.1+a.2 ∈ hole K ∧ num K a.1 < num K a.2 := by
  simp only [tris,Finset.mem_filter,Finset.mem_product] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
def S (K : ℕ) : Ph K := fun _ => 1
def T (K : ℕ) : Ph K := fun i => (i.val.2:ℝ)/4
theorem triAct {a : Key} (h : a ∈ (tris K).s) (v : Ph K) :
    (tris K).χ a v=v ⟨a.1,(triMem h).1⟩+v ⟨a.2,(triMem h).2.1⟩-v ⟨a.1+a.2,(triMem h).2.2.1⟩ := by
  obtain ⟨b,c,d,_⟩ := triMem h
  simp only [tris,XP.row,LinearMap.sub_apply,LinearMap.add_apply,atPos b,atPos c,atPos d]

theorem symS {a : Key} (h : a ∈ (tris K).s) : (tris K).χ a (S K)=1 := by
  rw [triAct h];simp [S]
theorem symT {a : Key} (h : a ∈ (tris K).s) : (tris K).χ a (T K)=0 := by
  rw [triAct h];simp [T];ring
theorem jumpS {i : Wave} (h : i ∈ grid K) : jump K i (S K)=0 := by
  rw [jump,LinearMap.sub_apply,atPos (ends h).2.1,atPos (ends h).2.2];simp [S]
theorem jumpT {i : Wave} (h : i ∈ grid K) : jump K i (T K)=1 := by
  rw [jump,LinearMap.sub_apply,atPos (ends h).2.1,atPos (ends h).2.2];simp [T,below];ring
def scheme (K : ℕ) (c b : Key → ℝ) : ((tris K).mkP c b).Triangles where
  i a := num K a.1
  j a := num K a.2
  E k i := if k=num K i.val then 1 else 0
  ord a ha := ⟨numPos (triMem ha).1,(triMem ha).2.2.2⟩
  uniq _ ha _ hb e g := Prod.ext (injNum (triMem ha).1 (triMem hb).1 e)
     (injNum (triMem ha).2.1 (triMem hb).2.1 g)
  coeff a ha k := by
    change (tris K).χ a _=_
    rw [triAct ha];simp [plusN]

end Exact
end

-- Source module Decompose
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}


def net (K : ℕ) (x : NS.Field) : Family (Ph K) Wave :=
  ⟨(grid K).filter (fun i => (forcePacket K x).c i≠0 ∨ (forcePacket K x).b i≠0),jump K⟩
theorem netGrid {i : Wave} (h : i ∈ (net K x).s) : i ∈ grid K := (Finset.mem_filter.mp h).1
def Q (K : ℕ) (x : NS.Field) :=
  (net K x).mkP (forcePacket K x).c (forcePacket K x).b
theorem qForce (K : ℕ) (x : NS.Field) (v : Ph K) :
    (Q K x).eval v=(forcePacket K x).eval v := by
  apply Finset.sum_subset (show (Q K x).s ⊆ (forcePacket K x).s from Finset.filter_subset _ _)
  intro j hj nj
  have E : ¬((forcePacket K x).c j≠0 ∨ (forcePacket K x).b j≠0) :=
    fun d => nj (Finset.mem_filter.mpr ⟨hj,d⟩)
  push Not at E
  simp [Q,Family.mkP,E]
theorem evalZ {V A : Type} [AddCommGroup V] [Module ℝ V] (p : Packet V A) :
    p.eval 0=p.m0 := by simp [Packet.eval,Packet.m0]
theorem constraint (K : ℕ) (x : NS.Field) (v : Ph K) :
    H K x v=0 ↔ (Q K x).eval v=(Q K x).m0 := by
  rw [H,sub_eq_zero,←evalZ (Q K x),qForce,qForce,evalZ]

variable {p q r : Wave}
theorem orient (a : Active p q r) (P : has (hole K) p) (B : has (hole K) q) (R : has (hole K) r) :
    ∃ j ∈ (tris K).s, j ∈ orbit p q r := by
  have make {u v w : Wave} (b : u ∈ hole K) (c : v ∈ hole K) (d : -w ∈ hole K)
      (g : -(u+v)=w) (m : (u,v) ∈ orbit p q r) (n : (v,u) ∈ orbit p q r) :
      ∃ j ∈ (tris K).s, j ∈ orbit p q r := by
    have ne : num K u≠num K v := by
      intro eq
      have z := triDet (show Triangle p q r from ⟨a.closed,a.nz⟩) m
      exact z (by simp [det,injNum b c eq,mul_comm])
    have u' : u+v ∈ hole K := by simpa [←g] using d
    rcases ne.lt_or_gt with l|l
    · exact ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨b,c⟩,u',l⟩,m⟩
    exact ⟨(v,u),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨c,b⟩,add_comm u v ▸ u',l⟩,n⟩
  have bad {u v w : Wave} (b : u ∈ hole K) (c : v ∈ hole K) (d : w ∈ hole K)
      (g : -(u+v)=w) : False := by
    have z := numPos d
    rw [←g,oppN,plusN] at z
    linarith [numPos b,numPos c]
  obtain ⟨s0,s1,_,s3,_,_,s6,s7,_,s9,_,_⟩ := a.sums
  rcases P with h|h <;> rcases B with j|j <;> rcases R with k|k
  · exact (bad h j k s0).elim
  · exact make h j k s0 (by simp [orbit]) (by simp [orbit])
  · exact make h k j s1 (by simp [orbit]) (by simp [orbit])
  · exact make j k (by simpa using h) s9 (by simp [orbit]) (by simp [orbit])
  · exact make j k h s3 (by simp [orbit]) (by simp [orbit])
  · exact make h k (by simpa using j) s7 (by simp [orbit]) (by simp [orbit])
  · exact make h j (by simpa using k) s6 (by simp [orbit]) (by simp [orbit])
  exact (bad h j k s6).elim

theorem triOff (a : Active p q r) (hp : p ∈ band K) (hq : q ∈ band K)
    (hr : r ∈ band K) (h : Off p q r) : ∃ j ∈ (tris K).s, j ∈ orbit p q r := by
  have z := a.distinct
  have good (t : Wave) (b : t ∈ band K) (n : t≠0) (u : t ∈ ({p,q,r,-p,-q,-r} : Finset Wave))
      (v : -t ∈ ({p,q,r,-p,-q,-r} : Finset Wave)) : has (hole K) t := by
    exact holeMem.mpr ⟨b,n,h t u,fun e => h _ v (by rw [e,neg_neg])⟩
  simp only [ne_eq] at z
  apply orient a
  · exact good p hp (by tauto) (by simp) (by simp)
  · exact good q hq (by tauto) (by simp) (by simp)
  exact good r hr (by tauto) (by simp) (by simp)

theorem product (x : NS.Field) (j : Key) (v : Ph K) :
    Link.prod (rot x v) j=(turnP (XP.row (hole K) j v)*(x j.1*x j.2*x (-(j.1+j.2)))).re := by
  unfold Link.prod rot
  rw [oddA]
  simp only [XP.row,LinearMap.sub_apply,LinearMap.add_apply,angle]
  rw [sub_eq_add_neg,turnAdd,turnAdd]
  congr 1;ring

theorem edgeRow (K : ℕ) (e : Wave) (v : Ph K) :
    XP.row (hole K) (e,-below e) v=jump K e v := by
  have t : ¬has (hole K) F4 := by simp [holeMem]
  simp only [has,not_or] at t
  have z : e + -below e=F4 := by ext <;> simp [below,F4,force]
  change angle v e+angle v (-below e)-angle v (e + -below e)=_
  rw [oddA,z]
  have U : angle v F4=0 := by simp [angle,XP.get,t.1,t.2]
  rw [U,sub_zero]
  simp [angle,jump,sub_eq_add_neg]

end Exact
end

-- Source module TransferSplit
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {p q r : Wave}
def hol (x : NS.Field) (j : Key) := x j.1*x j.2*x (-(j.1+j.2))
def Mix (K : ℕ) (x : NS.Field) (f : Ph K → ℝ) :=
  ∃ g h, (net K x).Spans g ∧ (tris K).Spans h ∧ ∀ v, f v=g v+h v
theorem Mix.left {f : Ph K → ℝ} (h : (net K x).Spans f) : Mix K x f :=
  ⟨f,_,h,(tris K).zero,fun _ => by simp⟩
theorem Mix.right {f : Ph K → ℝ} (h : (tris K).Spans f) : Mix K x f :=
  ⟨_,f,(net K x).zero,h,fun _ => by simp⟩
theorem Mix.zero {f : Ph K → ℝ} (h : ∀ v, f v=0) : Mix K x f := by
  rw [funext h];exact Mix.left (net K x).zero

theorem singleProd (hx : Initial K x) (a : Active p q r) (j : Key) (m : j ∈ orbit p q r)
    (u : ℝ) {I : Type} {F : Family (Ph K) I} {i : I} (s : i ∈ F.s)
    (z : ∀ v, XP.row (hole K) j v=F.χ i v) :
    F.Spans (fun v => u*Link.prod (rot x v) (p,q)) := by
  apply Family.one s (c:=u*(hol x j).re) (b:= -(u*(hol x j).im))
  intro v
  have E := a.same (rotInit hx v).1 m
  have G : Link.prod (rot x v) (p,q)=Link.prod (rot x v) j := by
    rw [E,Link.prod,a.sums.1]
  rw [G,product,z]
  simp only [hol,turnP,Complex.exp_ofReal_mul_I,Complex.add_re,Complex.add_im,
     Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem mixActive (hx : Initial K x) (a : Active p q r) (hp : p ∈ band K) (hq : q ∈ band K)
    (hr : r ∈ band K) (u : ℝ) :
    Mix K x (fun v => u*Link.prod (rot x v) (p,q)) := by
  by_cases off : Off p q r
  · obtain ⟨j,s,m⟩ := triOff a hp hq hr off
    exact Mix.right (singleProd hx a j m u s (fun _ => rfl))
  obtain ⟨e,he,E⟩ := Finset.mem_image.mp (forcedActive a hp hq hr off)
  have he' := (Finset.mem_sdiff.mp he).1
  have i := (edgeWeights (inEdge he').1).1
  have g : e ∈ grid K := by
    simp only [edges,Finset.mem_product,Finset.mem_erase] at he'
    exact Finset.mem_product.mpr ⟨he'.1,he'.2.2⟩
  have m : (e,-below e) ∈ orbit p q r := by rw [←E];simp [ec,orbit]
  by_cases z : ratio x e=0
  · apply Mix.zero
    intro v
    have d := a.same (rotInit hx v).1 m
    have j : Link.prod (rot x v) (p,q)=Link.prod (rot x v) (e,-below e) := by
      rw [d,Link.prod,a.sums.1]
    rw [j,product]
    simp [hx.1 (below e),show x e * conj (x (below e))=0 from z]
  have s : e ∈ (net K x).s := by
    apply Finset.mem_filter.mpr
    refine ⟨g,?_⟩
    simp only [forcePacket,ne_eq,neg_eq_zero,mul_eq_zero,i,false_or]
    by_contra! h
    exact z (Complex.ext h.1 h.2)
  exact Mix.left (singleProd hx a _ m u s (edgeRow K e))

theorem mixTerm (hx : Initial K x) (a : Key) (h : a ∈ Box K ×ˢ Box K) :
    Mix K x (fun v => sixfold (rot x v) a/6) := by
  rcases a with ⟨p,q⟩
  by_cases act : Active p q (-(p+q))
  · by_cases s : -(p+q) ∈ band K
    · obtain ⟨hp,hq⟩ := Finset.mem_product.mp h
      simp only [symFormula,mul_div_right_comm]
      apply mixActive hx act (memBox.mp hp) (memBox.mp hq) s
    exact Mix.zero fun v => by simp only [symFormula,Link.prod,(rotInit hx v).2.2 _ s,mul_zero,Complex.zero_re,zero_div]
  exact Mix.zero fun v => by simp [symInactive act]

theorem splitR (hx : Initial K x) :
    ∃ c b a d, ∀ v : Ph K, rawT (rot x v) =
       ((net K x).mkP c b).eval v + ((tris K).mkP a d).eval v := by
  have G (v : Ph K) : rawT (rot x v) = ∑ i ∈ Box K ×ˢ Box K, sixfold (rot x v) i/6 := by
    rw [←Finset.sum_div,eq_div_iff (by norm_num : (6:ℝ)≠0),mul_comm,←symSum (dec0 (rotInit hx v))]
    apply tsum_eq_sum
    rintro ⟨p,q⟩ u
    rw [Finset.mem_product] at u
    by_cases h : p ∈ Box K
    · have b : q ∉ band K := fun e => u ⟨h,memBox.mpr e⟩
      simp [symFormula,Link.prod,(rotInit hx v).2.2 _ b]
    simp [symFormula,Link.prod,(rotInit hx v).2.2 _ (mt memBox.mpr h)]
  have sum (s : Finset Key) (b : s ⊆ Box K ×ˢ Box K) :
      Mix K x (fun v => ∑ i ∈ s, sixfold (rot x v) i/6) := by
    induction s using Finset.induction_on with
    | empty => exact Mix.zero (fun _ => by simp)
    | @insert i s n ih =>
      rw [Finset.insert_subset_iff] at b
      obtain ⟨a,c,A,C,w⟩ := mixTerm hx i b.1
      obtain ⟨d,e,D,E,h⟩ := ih b.2
      refine ⟨_,_,A.add D,C.add E,fun v => ?_⟩
      dsimp only
      rw [Finset.sum_insert n];linarith [w v,h v]
  obtain ⟨_,_,⟨c,b,a⟩,⟨i,j,d⟩,e⟩ := sum _ (Finset.Subset.refl _)
  exact ⟨c,b,i,j,fun v => (G v).trans ((e v).trans (by rw [a,d]))⟩

end Exact
end

-- Source module Probe
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

structure Frame (K m : ℕ) (x : NS.Field) where
  hx : Initial K x
  flat : Flat K m ∅ x
  c : Wave → ℝ
  b : Wave → ℝ
  a : Key → ℝ
  d : Key → ℝ
  calcR : ∀ v, rawT (rot x v)=((net K x).mkP c b).eval v+((tris K).mkP a d).eval v

namespace Frame
variable (F : Frame K m x)
def P := (net K x).mkP F.c F.b
def N := (tris K).mkP F.a F.d
variable {v : Ph K} {u : ℝ → Ph K}
theorem sum (v : Ph K) : rawT (rot x v)=F.P.eval v+F.N.eval v := F.calcR v
theorem center : rawT x=F.P.m0+F.N.m0 := by
  simpa only [rotZero,evalZ] using F.sum 0

theorem smallSpeed (h : Packet.Speed u v) : ∃ C : ℝ, 0<C ∧ ∀ᶠ t in small, ‖u t‖ ≤ C*t := by
  let C := ‖v‖+1
  refine ⟨C,by unfold C;positivity,?_⟩
  have E (i : ↥(hole K)) : ∀ᶠ t in small, ‖u t i‖ ≤ C*t := by
    have H : Sharp.Jet 1 (fun t => u t i) (v i) := h (LinearMap.proj i)
    unfold Sharp.Jet at H
    have A : |v i| < C := lt_of_le_of_lt (norm_le_pi_norm v i) (by unfold C;linarith)
    filter_upwards [H.abs.eventually (gt_mem_nhds A),self_mem_nhdsWithin] with t b (p : 0<t)
    rw [abs_div,pow_one,abs_of_pos p] at b
    exact ((div_lt_iff₀ p).mp b).le
  filter_upwards [eventually_all.mpr E,self_mem_nhdsWithin] with t e (p : 0<t)
  exact (pi_norm_le_iff_of_nonneg (by unfold C;positivity)).mpr e

theorem tends (h : Packet.Speed u v) : Tendsto u small (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have H : Sharp.Jet 1 (fun t => u t i) (v i) := h (LinearMap.proj i)
  simpa [Sharp.Jet] using H.lower (k:=0) (by decide)

def onQ (x : NS.Field) (u : ℝ → Ph K) :=
  ∀ᶠ t in small, (Q K x).eval (u t)=(Q K x).m0

include F in
theorem probe (h : Packet.Speed u v) (e : onQ x u) :
    Sample K m x (fun t => change K x (u t)) := by
  obtain ⟨C,c,J⟩ := smallSpeed h
  obtain ⟨B,b,W⟩ := rotCost F.hx m
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [e,J,(tends h).eventually W] with t ht S L
  have M := (rotMatch F.hx (u t)).mpr ((constraint _ _ _).mpr ht)
  exact ⟨⟨_,rotInit F.hx _,by simpa only [Finset.coe_empty] using M⟩,
    Size.mono L (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left S b.le),rfl⟩

theorem still {p : Packet (Ph K) Wave} (e : ∀ i ∈ p.s, p.χ i v=0) (z : Ph K) (t : ℝ) :
    p.eval (z+t • v)=p.eval z := by
  exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
theorem freeS (z : Ph K) (t : ℝ) :
    F.P.eval (z+t • S K)=F.P.eval z :=
  still (p:=F.P) (fun _ hi => jumpS (netGrid hi)) z t
theorem freeT (z : Ph K) (t : ℝ) :
    F.N.eval (z+t • T K)=F.N.eval z :=
  Finset.sum_congr rfl fun i hi => by
    have g : F.N.χ i (T K)=0 := symT hi
    simp [g]
theorem projected (h : Packet.Speed u v) (e : onQ x u) :
    Projection K m x (fun t => F.N.eval (u t)) := by
  have s (a : ℝ) : Sample K m x (fun t => change K x (u t+(t*a) • S K)) := by
    apply F.probe (v:=v+a • S K)
    · intro l
      simpa [smul_eq_mul,mul_assoc] using (h l).add (Packet.simple (a*l (S K)))
    filter_upwards [e] with t ht
    exact (still (p:=Q K x) (v:=S K) (fun _ hi => jumpS (netGrid hi)) _ _).trans ht
  refine ⟨_,_,_,s 1,s (-1),F.probe h e,Eventually.of_forall fun t => ?_⟩
  have B := F.N.central (T:=S K) (fun _ hi => symS hi) (u t) t
  simp only [change,F.sum,F.freeS,mul_one,mul_neg]
  linarith

theorem packet3 (h : Packet.Speed u v) (e : onQ x u) :
    Sharp.Jet 3 (fun t => F.N.eval (u t)) 0 := (F.projected h e).flat F.flat

theorem straight (v : Ph K) : Packet.Speed (fun t : ℝ => t • v) v := by
  intro l
  simpa [smul_eq_mul] using Packet.simple (l v)

theorem nZero : F.N.m0=0 := by
  have J := F.packet3 (straight 0) (by simp [onQ,evalZ])
  exact (F.N.speed_ray (straight 0)).z0 (J.lower (by decide))

def vanish (F : Frame K m x) (k : ℕ) := ∀ u v, Packet.Speed u v → onQ x u →
  Sharp.Jet k (fun t => F.P.eval (u t)-F.P.m0) 0

theorem part3 : F.vanish 3 := by
  intro u v h e
  have J := (((F.probe h e).flat F.flat).lower (k:=3) (by decide)).sub (F.packet3 h e)
  rw [sub_zero] at J
  exact J.congr (Eventually.of_forall fun t => by rw [change,F.sum,F.center,F.nZero];ring)

theorem part5 (z : ∀ v, F.N.eval v=0) : F.vanish 5 := by
  intro u v h e
  simpa only [change,F.sum,F.center,F.nZero,z,add_zero] using (F.probe h e).flat F.flat

def constantP (F : Frame K m x) := ∀ᶠ v in 𝓝 0, (Q K x).eval v=(Q K x).m0 → F.P.eval v=F.P.m0
def doneAt (K : ℕ) (x : NS.Field) := ∀ᶠ v : Ph K in 𝓝 0, (Q K x).eval v=(Q K x).m0 → rawT (rot x v)=rawT x
theorem finish (c : F.constantP) (z : ∀ v, F.N.eval v=0) : doneAt K x := by
  filter_upwards [c] with v h hv
  rw [F.sum,F.center,h hv,z,F.nZero]
theorem carries (c : F.constantP) : F.N.Carries (Q K x) K m x := by
  intro u v h e
  obtain ⟨B,b,D⟩ := F.probe h e
  refine ⟨B,b,?_⟩
  filter_upwards [D,(tends h).eventually c,e] with t d g w
  obtain ⟨y,a,z⟩ := d
  refine ⟨y,a,?_⟩
  rw [←z,change,F.sum,F.center,g w,F.nZero]
  ring
end Frame

end Exact
end

-- Source module RootPacket
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

abbrev Sig := ℤ × ℤ × ℤ
def std (i j k : ℤ) : Sig :=
  if i=k then (j,j,j) else if j=k then (i,i,i) else if i≤j then (i,j,k) else (j,i,k)
def signL (t : Sig) : (ℤ → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj t.1 : (ℤ → ℝ) →ₗ[ℝ] ℝ)+(LinearMap.proj t.2.1 : (ℤ → ℝ) →ₗ[ℝ] ℝ)-(LinearMap.proj t.2.2 : (ℤ → ℝ) →ₗ[ℝ] ℝ)
theorem signStd (i j k : ℤ) (z : ℤ → ℝ) : signL (std i j k) z=z i+z j-z k := by
  change z (std i j k).1+z (std i j k).2.1-z (std i j k).2.2=_
  unfold std
  split_ifs <;> simp_all <;> ring

def sig (f : ↥(hole K) → ℤ) (a : Key) : Sig :=
  if h : a ∈ (tris K).s then std (f ⟨_,(triMem h).1⟩) (f ⟨_,(triMem h).2.1⟩)
        (f ⟨_,(triMem h).2.2.1⟩) else (0,0,0)

def pool (f : ↥(hole K) → ℤ) : Family (ℤ → ℝ) Sig := ⟨(tris K).s.image (sig f),signL⟩

theorem standard {f : ↥(hole K) → ℤ} {s : Sig} (h : s ∈ (pool f).s) :
    s.1≤s.2.1 ∧ ((s.1=s.2.2 ∨ s.2.1=s.2.2) → s.1=s.2.2 ∧ s.2.1=s.2.2) := by
  obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp h
  rw [sig,dite_eq_left m]
  unfold std
  split_ifs <;> simp <;> omega
def labels (f : ↥(hole K) → ℤ) (c b : Sig → ℝ) : ((pool f).mkP c b).Labels where
  i := Prod.fst
  j a := a.2.1
  k a := a.2.2
  E k i := if k=i then 1 else 0
  S := fun _ => 1
  unit a _ := by change (1:ℝ)+1-1=1;norm_num
  order _ h := (standard h).1
  normal _ h := (standard h).2
  uniq _ _ _ _ a b c := Prod.ext a (Prod.ext b c)
  coeff _ _ _ := rfl
namespace Frame
variable (F : Frame K m x)
def fixed (x : NS.Field) (v : Ph K) := ∀ i ∈ (net K x).s, jump K i v=0
theorem fZero {v : Ph K} (h : fixed x v) :
    (Q K x).eval v=(Q K x).m0 ∧ F.P.eval v=F.P.m0 := by
  have E (c b : Wave → ℝ) :
      ((net K x).mkP c b).eval v=((net K x).mkP c b).m0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have e : ((net K x).mkP c b).χ i v=0 := h i hi
    rw [e];simp
  exact ⟨E _ _,E _ _⟩

theorem regroup (f : ↥(hole K) → ℤ) :
    (pool f).Spans (fun z => F.N.eval (z ∘ f)) := by
  unfold Packet.eval
  apply Family.collect
  intro i hi
  change i ∈ (tris K).s at hi
  have a : sig f i ∈ (pool f).s := Finset.mem_image_of_mem _ hi
  apply Family.one a (c:=F.N.c i) (b:=F.N.b i)
  intro z
  have e : F.N.χ i (z ∘ f)=(pool f).χ (sig f i) z := by
    change (tris K).χ i (z ∘ f)=signL (sig f i) z
    rw [triAct hi,sig,dite_eq_left hi,signStd];rfl
  rw [e]

theorem component_zero {v : Ph K} (h : fixed x v) : F.N.eval v=0 := by
  let R := Set.range v
  letI : Fintype R := Set.fintypeRange v
  let e := Fintype.equivFin R
  let f : ↥(hole K) → ℤ := fun i => (e ⟨v i,i,rfl⟩).val
  have eq (i j) : f i=f j ↔ v i=v j := by
    simp [f,e.injective.eq_iff,Fin.val_inj,Subtype.ext_iff]
  have liftZ (z : ℤ → ℝ) : fixed x (z ∘ f) := by
    intro i hi
    have b := ends (netGrid hi)
    have g := h i hi
    rw [jump,LinearMap.sub_apply,atPos b.2.1,atPos b.2.2,sub_eq_zero] at g
    rw [jump,LinearMap.sub_apply,atPos b.2.1,atPos b.2.2,sub_eq_zero]
    exact congrArg z ((eq _ _).mpr g)
  obtain ⟨c,b,E⟩ := F.regroup f
  let B := (pool f).mkP c b
  have D := labels f c b
  have Z (z : ℤ → ℝ) : Sharp.Jet 5 (fun t : ℝ => B.eval (t • z)-B.eval 0) 0 := by
    have A (t : ℝ) : fixed x (t • (z ∘ f)) :=
      fun i hi => by rw [map_smul,liftZ z i hi,smul_zero]
    have g := (F.probe (straight (z ∘ f)) (Eventually.of_forall fun t => (F.fZero (A t)).1)).flat F.flat
    apply g.congr
    apply Eventually.of_forall
    intro t
    change change K x (t • (z ∘ f))=B.eval (t • z)-B.eval 0
    rw [change,F.sum,F.center,(F.fZero (A t)).2,←evalZ F.N]
    have U : F.N.eval (t • (z ∘ f))=B.eval (t • z) := E (t • z)
    have W : F.N.eval 0=B.eval 0 := E 0
    rw [U,W];ring
  have R' := B.component D.separated D.S D.unit Z
  let z : ℤ → ℝ := fun k => if a : ∃ i, f i=k then v a.choose else 0
  have zv : z ∘ f=v := by
    funext i
    have a : ∃ j, f j=f i := ⟨i,rfl⟩
    simp only [Function.comp_apply,z,dite_eq_left a]
    exact (eq _ _).mp a.choose_spec
  rw [←zv]
  exact (E z).trans (R' z)
end Frame

end Exact
end

-- Source module RigidX
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
abbrev inds (K : ℕ) (x : NS.Field) := (net K x).s
variable {i j : Wave}
theorem alive (hi : i ∈ inds K x) : (Q K x).c i ≠ 0 ∨ (Q K x).b i ≠ 0 := (Finset.mem_filter.mp hi).2
theorem oneT (K : ℕ) (x : NS.Field) : (Q K x).UnitDir (T K) := fun _ h => jumpT (netGrid h)
def lin (p : Packet (Ph K) Wave) : Form (Ph K) := ∑ i ∈ p.s, p.b i • p.χ i
theorem linE (p : Packet (Ph K) Wave) (v) : lin p v=p.m1 v := by
  simp [lin,Packet.m1,LinearMap.sum_apply]
theorem axis1 {c b : Wave → ℝ} (hi : i ∈ inds K x) :
    ((net K x).mkP c b).m1 (step K i)=b i := by
  change (∑ j ∈ inds K x, b j * jump K j (step K i))=_
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [dual (netGrid hi)]
  intro j hj ne
  simp [dual (netGrid hj),ne]
theorem axis2 {c b : Wave → ℝ} (hi : i ∈ inds K x) (v : Ph K) :
    ((net K x).mkP c b).m2 v (step K i)=c i * jump K i v := by
  change (∑ j ∈ inds K x, c j * jump K j v * jump K j (step K i))=_
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [dual (netGrid hi)]
  intro j hj ne
  simp [dual (netGrid hj),ne]
theorem axisSq {c b : Wave → ℝ} (hi : i ∈ inds K x) :
    ((net K x).mkP c b).m2 (step K i) (step K i)=c i := by
  rw [axis2 hi,dual (netGrid hi),if_pos rfl,mul_one]
theorem pairSq {c b : Wave → ℝ} (hi : i ∈ inds K x) (hj : j ∈ inds K x) (ne : i≠j) (a : ℝ) :
    ((net K x).mkP c b).m2 (step K i+a • step K j) (step K i+a • step K j)=c i+a^2*c j := by
  rw [Packet.quad,axisSq hi,axisSq hj,axis2 hj,dual (netGrid hj),if_neg ne.symm];ring

namespace Frame
variable (F : Frame K m x)
theorem seen {v : Ph K} {a : ℝ} {u : ℝ → Ph K}
    (h : Packet.Speed u (v+a • T K)) (e : onQ x u) : F.N.Seen 3 v := by
  refine ⟨u,?_,F.packet3 h e⟩
  intro i hi
  have E := h (F.N.χ i)
  have g : F.N.χ i (T K)=0 := symT hi
  simpa [g] using E

theorem transverse (ht : (Q K x).m1 (T K)≠0) : ∀ z, F.N.eval z=0 := by
  apply (scheme K F.a F.d).erase
  apply F.N.all_rays
  have A (v : Ph K) : F.N.Seen 3 v := by
    let q := Q K x
    have d : q.m1 ((q.m1 (T K))⁻¹ • T K)=1 := by
      rw [←linE,map_smul,smul_eq_mul,linE];exact inv_mul_cancel₀ ht
    let a := -(q.m1 v)/q.m1 (T K)
    have b : q.m1 (v+a • T K)=0 := by
      rw [q.lin,div_mul_cancel₀ _ ht];ring
    obtain ⟨u,p,e⟩ := q.path d b
    exact F.seen p e
  exact fun v => ⟨0,A _,A _,A _,A _⟩

theorem rigid (w : ∀ᶠ v : Ph K in 𝓝 0, (Q K x).eval v=(Q K x).m0 → fixed x v)
    (F : Frame K m x) : doneAt K x := by
  filter_upwards [w] with v h hv
  rw [F.sum,F.center,(F.fZero (h hv)).2,F.component_zero (h hv),F.nZero]
end Frame

theorem coverageBy (hx : Initial K x) (hm : 12≤m)
    (rigid : Frame K m x → Frame.doneAt K x) : Coverage K m hx := by
  by_cases f : Flat K m ∅ x
  · obtain ⟨c,b,a,d,e⟩ := splitR hx
    have W := rigid ⟨hx,f,c,b,a,d,e⟩
    left
    filter_upwards [liftBack hx,(liftSmall hx).eventually W] with y H' W'
    have M := (rotMatch hx (lift y)).mp (by rw [←H'];simpa only [Finset.coe_empty] using y.agrees)
    rw [H']
    exact W' ((constraint K x _).mp M)
  apply coverage_of_bound (ν:=1) (by norm_num) hm hx
  intro r hr
  exact le_of_not_gt fun h => f (flat_of_gt (by norm_num) hm hx hr h)

theorem noEdges (hx : Initial K x) (hm : 12≤m) (e : inds K x=∅) : Coverage K m hx := by
  apply coverageBy hx hm
  exact Frame.rigid (Eventually.of_forall fun v _ i hi => by change i ∈ inds K x at hi;rw [e] at hi;simp at hi)
end Exact
end

-- Source module NullX
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {i j : Wave}
def critical (K : ℕ) (x : NS.Field) := ∀ i ∈ inds K x, (Q K x).b i=0

theorem cosBend {c b : Wave → ℝ} (z : ∀ i ∈ inds K x,b i=0) (v : Ph K) :
    let p := (net K x).mkP c b
    p.m2 (bend v) (bend v) = -2*(p.eval v-p.m0) := by
  intro p
  unfold Packet.eval Packet.m0 Packet.m2
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change c i*jump K i (bend v)*jump K i (bend v)=
    -2*(c i*Real.cos (jump K i v)+b i*Real.sin (jump K i v)-c i)
  rw [z i hi,bendE (netGrid hi)]
  have D := Real.cos_two_mul' (jump K i v/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at D
  rw [D]; nlinarith [congrArg (fun t => c i*t) (Real.sin_sq_add_cos_sq (jump K i v/2))]

theorem unbend (v : Ph K) : ∃ u, Packet.Speed u v ∧ ∀ᶠ t : ℝ in small, bend (u t)=t • v := by
  let i := ContinuousLinearEquiv.refl ℝ (Ph K)
  have D := bendDer K
  have d : HasStrictFDerivAt (@bend K) (i : Ph K →L[ℝ] Ph K) 0 := by
    have r := D.1.hasStrictFDerivAt
    rw [D.2.fderiv] at r
    exact r
  let g := d.localInverse _ _ _
  have Z : g 0=0 := by simpa only [bendZ] using d.localInverse_apply_image
  have G : HasFDerivAt g (ContinuousLinearMap.id ℝ (Ph K)) 0 := by
    have dd := d.to_localInverse.hasFDerivAt
    rw [bendZ] at dd
    exact dd
  have A : Tendsto (fun t : ℝ => t • v) small (𝓝 0) := by simpa using smallId.smul_const v
  refine ⟨fun t : ℝ => g (t • v),?_,A.eventually (by simpa only [bendZ] using d.eventually_right_inverse)⟩
  intro l
  have H : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have T : HasDerivAt (fun t : ℝ => l (g (t • v))) (l v) 0 := by
    have J := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ((show HasFDerivAt g
      (ContinuousLinearMap.id ℝ (Ph K)) ((0:ℝ) • v) by simpa using G).comp_hasDerivAt 0 H)
    exact J
  simpa [Sharp.Jet,Function.comp_def,Z,smul_eq_mul,div_eq_inv_mul] using T.tendsto_slope_zero_right

def R (K : ℕ) (x : NS.Field) (v : Ph K) := (Q K x).m2 v v
theorem nullLift (hc : critical K x) {v : Ph K} (e : R K x v=0) :
    ∃ u, Packet.Speed u v ∧ Frame.onQ x u := by
  obtain ⟨u,h,E⟩ := unbend v
  refine ⟨u,h,?_⟩
  filter_upwards [E] with t ht
  have B : (Q K x).m2 (bend (u t)) (bend (u t)) = -2*((Q K x).eval (u t)-(Q K x).m0) :=
    cosBend (c:=(Q K x).c) hc _
  have g : (Q K x).m2 (t • v) (t • v)=t^2*R K x v := by
    unfold R Packet.m2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp;ring
  rw [ht,g,e] at B;linarith

theorem definite (hc : critical K x) {s : ℝ} (pos : ∀ i ∈ inds K x,0<s*(Q K x).c i)
    (F : Frame K m x) : Frame.doneAt K x := by
  apply Frame.rigid _ F
  have A (i : Wave) : ∀ᶠ v : Ph K in 𝓝 0, jump K i v / 2 ∈ Ioo (-Real.pi) Real.pi := by
    have H := ((linA (jump K i)).continuousAt.tendsto.div_const (2:ℝ))
    simp only [map_zero,zero_div] at H
    exact H.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [(eventually_all_finite (inds K x).finite_toSet
    (p:=fun i v => jump K i v/2 ∈ Ioo (-Real.pi) Real.pi)).mpr (fun i _ => A i)] with v h hv i hi
  let q := Q K x
  have E : q.m2 (bend v) (bend v)= -2*(q.eval v-q.m0) := cosBend (c:=q.c) hc _
  let f := fun j => s*q.c j*(jump K j (bend v))^2
  have Z : ∑ j ∈ inds K x, f j=0 := by
    calc
      _ = s*q.m2 (bend v) (bend v) := by
        unfold Packet.m2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change s*q.c j*(jump K j (bend v))^2=s*(q.c j*jump K j (bend v)*jump K j (bend v))
        ring
      _ = 0 := by rw [E,show q.eval v=q.m0 from hv];ring
  have W := (Finset.sum_eq_zero_iff_of_nonneg (f:=f) (s:=inds K x)
    (fun j hj => mul_nonneg (pos j hj).le (sq_nonneg _))).mp Z i hi
  have z := (mul_eq_zero.mp W).resolve_left (pos i hi).ne'
  rw [bendE (netGrid hi),sq_eq_zero_iff] at z
  have U := h i hi
  have d := (Real.sin_eq_zero_iff_of_lt_of_lt U.1 U.2).mp (by linarith)
  linarith

end Exact
end

-- Source module IndefX
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem conR (K : ℕ) (x : NS.Field) : Continuous (R K x) := by
  unfold R Packet.m2
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.mul ((Q K x).χ i).continuous_of_finiteDimensional).mul
    ((Q K x).χ i).continuous_of_finiteDimensional

theorem crossing {w : Ph K} (e : R K x w * R K x (w-T K)<0) :
    ∃ a : ℝ, R K x (w+a • T K)=0 := by
  let f := fun t : ℝ => R K x (w+t • T K)
  have c : Continuous f := (conR K x).comp (continuous_const.add (continuous_id.smul continuous_const))
  have A : f 0=R K x w := by simp [f]
  have B : f (-1)=R K x (w-T K) := by simp [f,sub_eq_add_neg]
  have m : (0:ℝ) ∈ f '' Icc (-1) 0 := by
    rcases mul_neg_iff.mp e with h|h
    · apply intermediate_value_Icc (by norm_num : (-1:ℝ)≤0) c.continuousOn
      rw [A,B];exact ⟨h.2.le,h.1.le⟩
    apply intermediate_value_Icc' (by norm_num : (-1:ℝ)≤0) c.continuousOn
    rw [A,B];exact ⟨h.1.le,h.2.le⟩
  obtain ⟨a,_,H⟩ := m
  exact ⟨a,H⟩
theorem spread {w : Ph K} (e : R K x w * R K x (w-T K)<0) :
    Packet.Four (fun v => ∃ a : ℝ, R K x (v+a • T K)=0) := by
  intro v
  have E (j : ℝ) : ∀ᶠ t : ℝ in small, ∃ a : ℝ,
      R K x (t⁻¹ • w + j • v + a • T K)=0 := by
    have H : Tendsto (fun t : ℝ => w+t • (j • v)) small (𝓝 w) := by
      simpa using (smallId.smul_const (j • v)).const_add w
    have A := ((conR K x).continuousAt.tendsto.comp H).mul
      ((conR K x).continuousAt.tendsto.comp (H.sub_const (T K)))
    filter_upwards [A.eventually (gt_mem_nhds e),self_mem_nhdsWithin] with t b (p : 0<t)
    obtain ⟨a,h⟩ := crossing (w:=w+t • (j • v)) b
    refine ⟨t⁻¹*a,?_⟩
    rw [mul_smul,←show t⁻¹ • (w+t • (j • v))=t⁻¹ • w+j • v by rw [smul_add,inv_smul_smul₀ p.ne'],←smul_add]
    generalize w+t • (j • v)+a • T K=u at *
    calc
      _ = (t⁻¹)^2*R K x u := by
        unfold R Packet.m2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp;ring
      _ = 0 := by rw [h,mul_zero]
  obtain ⟨t,a,b,c,d⟩ := ((E 0).and ((E 1).and ((E 2).and (E 3)))).exists
  exact ⟨t⁻¹ • w,by simpa using a,b,c,d⟩

theorem stepR {i : Wave} (hi : i ∈ inds K x) :
    R K x (step K i-T K)=R K x (T K)-(Q K x).c i := by
  have G : R K x (step K i-T K)=R K x (T K+(-1:ℝ) • step K i) := by
    rw [neg_one_smul,←sub_eq_add_neg,←neg_sub (T K) (step K i)]
    simp [R,Packet.m2]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [G,R,Packet.quad]
  have E : (Q K x).m2 (T K) (step K i)=(Q K x).c i := by
    unfold Q;rw [axis2 hi,jumpT (netGrid hi),mul_one];rfl
  have D : R K x (step K i)=(Q K x).c i := axisSq hi
  unfold R at *
  rw [E,D];ring


namespace Frame
variable (F : Frame K m x)
theorem criticalDone (hc : critical K x) (F : Frame K m x) : doneAt K x := by
  let q := Q K x
  have nz (i) (hi : i ∈ inds K x) : q.c i≠0 := (alive hi).resolve_right (not_not.mpr (hc i hi))
  by_cases a : ∀ i ∈ inds K x,0<q.c i
  · exact definite hc (s:=1) (fun i hi => by rw [one_mul];exact a i hi) F
  by_cases b : ∀ i ∈ inds K x,q.c i<0
  · exact definite hc (s:=-1) (fun i hi => by simpa using b i hi) F
  push Not at a b
  obtain ⟨i,hi,ai⟩ := a
  obtain ⟨j,hj,bj⟩ := b
  have I := lt_of_le_of_ne ai (nz i hi)
  have J := lt_of_le_of_ne bj (nz j hj).symm
  have cross : ∃ w, R K x w * R K x (w-T K)<0 := by
    rcases le_total 0 (R K x (T K)) with h|h
    · refine ⟨step K i,?_⟩
      rw [stepR hi,show R K x (step K i)=q.c i from axisSq hi]
      exact mul_neg_of_neg_of_pos I (sub_pos.mpr (I.trans_le h))
    refine ⟨step K j,?_⟩
    rw [stepR hj,show R K x (step K j)=q.c j from axisSq hj]
    exact mul_neg_of_pos_of_neg J (sub_neg.mpr (h.trans_lt J))
  obtain ⟨w,W⟩ := cross
  have Z : ∀ z, F.N.eval z=0 := by
    apply (scheme K F.a F.d).erase
    apply F.N.all_rays
    have H (v) (d : ∃ t : ℝ, R K x (v+t • T K)=0) : F.N.Seen 3 v := by
      obtain ⟨t,g⟩ := d
      obtain ⟨u,h,e⟩ := nullLift hc g
      exact F.seen h e
    intro v
    obtain ⟨y,a,b,c,d⟩ := spread W v
    exact ⟨y,H _ a,H _ b,H _ c,H _ d⟩
  apply F.finish _ Z
  have M (v) (d : R K x v=0) : F.P.m1 v=0 := by
    obtain ⟨u,h,e⟩ := nullLift hc d
    exact (F.P.speed_ray h).j1.unique ((F.part3 _ _ h e).lower (by decide))
  have B (l) (hl : l ∈ inds K x) : F.b l=0 := by
    obtain ⟨r,hr,ne,p⟩ : ∃ r ∈ inds K x, l≠r ∧ 0< -q.c l/q.c r := by
      rcases lt_or_gt_of_ne (nz l hl) with u|u
      · exact ⟨j,hj,fun e => (ne_of_lt (u.trans J)) (congrArg q.c e),div_pos (neg_pos.mpr u) J⟩
      exact ⟨i,hi,fun e => (ne_of_gt (I.trans u)) (congrArg q.c e),div_pos_of_neg_of_neg (neg_neg_of_pos u) I⟩
    have A (a : ℝ) (ha : a^2= -q.c l/q.c r) : F.b l + a * F.b r=0 := by
      have g : R K x (step K l+a • step K r)=0 := by
        rw [show R K x (step K l+a • step K r)=q.c l+a^2*q.c r from pairSq hl hr ne a,
          ha,div_mul_cancel₀ _ (nz r hr),add_neg_cancel]
      have m := M _ g
      rwa [F.P.lin,show F.P.m1 (step K l)=F.b l from axis1 hl,show F.P.m1 (step K r)=F.b r from axis1 hr] at m
    linarith [A _ (Real.sq_sqrt p.le),A _ ((neg_sq _).trans (Real.sq_sqrt p.le))]
  have U (v) : F.P.m1 v=0 := Finset.sum_eq_zero fun k hk => by
    change F.b k * _=0
    rw [B k hk,zero_mul]
  have C (v) (d : R K x v=0) : F.P.m2 v v=0 := by
    obtain ⟨u,h,e⟩ := nullLift hc d
    have H := (F.P.speed_ray h).j2
    simp only [U,sub_zero] at H
    linarith [H.unique ((F.part3 _ _ h e).lower (by decide))]
  apply Eventually.of_forall
  intro v hv
  have D : R K x (bend v)= -2*((Q K x).eval v-(Q K x).m0) := cosBend (c:=q.c) hc _
  rw [hv,sub_self,mul_zero] at D
  have E : F.P.m2 (bend v) (bend v)= -2*(F.P.eval v-F.P.m0) := cosBend (c:=F.c) B v
  linarith [C _ D]
end Frame

end Exact
end

-- Source module DiagX
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

open Sharp.Edge
variable {i j : Wave}
def dCos (K : ℕ) (x : NS.Field) (d : Wave → ℝ) (v : Ph K) :=
  ∑ i ∈ inds K x, d i * Edge.Y (jump K i v)
def sq (K : ℕ) (x : NS.Field) (d : Wave → ℝ) (v : Ph K) :=
  ((net K x).mkP d (fun _ => 0)).m2 v v
def kernelD (K : ℕ) (x : NS.Field) (d : Wave → ℝ) :=
  ∀ v, (Q K x).m1 v=0 → sq K x d v=0

theorem dCosJet {u : ℝ → Ph K} {v} (h : Packet.Speed u v) (x : NS.Field) (d : Wave → ℝ) :
    Sharp.Jet 2 (fun t => dCos K x d (u t)) (-sq K x d v/2) := by
  let p := (net K x).mkP d (fun _ => 0)
  have D := (p.speed_ray h).j2
  have E (w) : p.eval w-p.m0-p.m1 w=dCos K x d w := by
    have H : p.m1 w=0 := by simp [p,Family.mkP,Packet.m1]
    rw [H,sub_zero,Packet.eval,Packet.m0,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change d i*Real.cos (jump K i w)+0*_ - d i=d i*Edge.Y (jump K i w)
    unfold Edge.Y;ring
  exact D.congr (Eventually.of_forall fun _ => E _)

structure Pivot (K : ℕ) (x : NS.Field) where
  j : Wave
  hj : j ∈ inds K x
  nz : (Q K x).b j≠0
namespace Pivot
variable (p : Pivot K x)
def a (i : Wave) := -(Q K x).b i / (Q K x).b p.j
def n := ((Q K x).b p.j)⁻¹ • step K p.j
theorem norm : (Q K x).m1 p.n=1 := by
  rw [n,←linE,map_smul,smul_eq_mul,linE,show (Q K x).m1 (step K p.j)=(Q K x).b p.j from axis1 p.hj]
  exact inv_mul_cancel₀ p.nz
theorem tang (hi : i ∈ inds K x) :
    (Q K x).m1 (step K i+p.a i • step K p.j)=0 := by
  rw [Packet.lin,show (Q K x).m1 (step K i)=(Q K x).b i from axis1 hi,
    show (Q K x).m1 (step K p.j)=(Q K x).b p.j from axis1 p.hj,a,div_mul_cancel₀ _ p.nz]
  ring

theorem test {d} (z : kernelD K x d) (hi : i ∈ inds K x) (e : i≠p.j) :
    d i+(p.a i)^2*d p.j=0 := (pairSq (c:=d) (b:=fun _ => 0) hi p.hj e _).symm.trans
      (z _ (p.tang hi))

theorem off {d} (z : kernelD K x d) (hi : i ∈ inds K x) (g : (Q K x).b i=0) :
    d i=0 := by
  have e : (Q K x).m1 (step K i)=0 := (axis1 (c:=(Q K x).c) (b:=(Q K x).b) hi).trans g
  exact (axisSq (b:=fun _ => 0) hi).symm.trans (z _ e)

theorem sparse {d} (z : kernelD K x d) (m : d p.j≠0) (hi : i ∈ inds K x)
    (e : i≠p.j) (g : (Q K x).b i≠0) {k} (hk : k ∈ inds K x) (ki : k≠i) (kj : k≠p.j) :
    (Q K x).b k=0 := by
  by_contra b
  let w : Pivot K x := ⟨i,hi,g⟩
  have A := p.test z hi e
  have B := p.test z hk kj
  have C : d k+(w.a k)^2*d i=0 := w.test z hk ki
  have D : w.a k*p.a i= -p.a k := by
    change (-(Q K x).b k / (Q K x).b i)*p.a i=_
    unfold a
    have h := p.nz
    field_simp
    <;>ring
  have H : (p.a k)^2*d p.j=0 := by
    have eq : (w.a k)^2*(p.a i)^2=(p.a k)^2 := by rw [←mul_pow,D,neg_sq]
    have h := congrArg (fun t => (w.a k)^2*t) A
    rw [mul_add,←mul_assoc,eq] at h
    linarith
  exact (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr b) p.nz)) m) H
end Pivot

namespace Frame
variable (F : Frame K m x)
theorem residual (p : Pivot K x) :
    ∃ d, kernelD K x d ∧ ∀ v, (Q K x).eval v=(Q K x).m0 → F.P.eval v-F.P.m0=dCos K x d v := by
  let q := Q K x
  let l := F.b p.j / q.b p.j
  let d := fun i => F.c i-l*q.c i
  have prop (i) (hi : i ∈ inds K x) : F.b i=l*q.b i := by
    obtain ⟨u,h,f⟩ := q.path p.norm (p.tang hi)
    have t := (F.P.speed_ray h).j1.unique ((F.part3 _ _ h f).lower (by decide))
    rw [F.P.lin,show F.P.m1 (step K i)=F.b i from axis1 hi,show F.P.m1 (step K p.j)=F.b p.j from axis1 p.hj] at t
    change F.b i+(-q.b i/q.b p.j)*F.b p.j=0 at t
    unfold l
    linear_combination t
  have e (v) (hv : q.eval v=q.m0) : F.P.eval v-F.P.m0=dCos K x d v := by
    rw [←sub_zero (F.P.eval v-F.P.m0),←mul_zero l,←sub_self q.m0]
    conv_lhs => rhs;rhs;lhs;rw [←hv]
    simp only [Packet.eval,Packet.m0,←Finset.sum_sub_distrib,Finset.mul_sum]
    change (∑ i ∈ inds K x, (F.c i*Real.cos (jump K i v)+F.b i*Real.sin (jump K i v)-F.c i))-
      (∑ i ∈ inds K x,l*(q.c i*Real.cos (jump K i v)+q.b i*Real.sin (jump K i v)-q.c i))=_
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [prop i hi];unfold d Edge.Y;ring
  refine ⟨d,?_,e⟩
  intro v hv
  obtain ⟨u,h,f⟩ := q.path p.norm hv
  have A := (F.part3 _ _ h f).congr (f.mono fun t ht => e _ ht)
  linarith [(dCosJet h x d).unique (A.lower (by decide))]
end Frame
end Exact
end

-- Source module AxisX
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {i j : Wave}
def part (K : ℕ) (x : NS.Field) (g : Wave → ℝ) (f : Wave → ℝ) :=
  ∑ l ∈ inds K x, g l*f l
theorem partOne {g} (hj : j ∈ inds K x)
    (e : ∀ l ∈ inds K x, l≠j → g l=0) (f) : part K x g f=g j*f j := by
  unfold part
  rw [Finset.sum_eq_single_of_mem j hj]
  intro k hk ne
  rw [e k hk ne,zero_mul]
theorem partTwo {g} (hj : j ∈ inds K x) (hi : i ∈ inds K x) (ij : i≠j)
    (e : ∀ l ∈ inds K x, l≠i → l≠j → g l=0) (f) :
    part K x g f=g i*f i+g j*f j := by
  unfold part
  rw [←Finset.add_sum_erase _ _ hi,Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨ij.symm,hj⟩)]
  intro k hk ne
  have H := Finset.mem_erase.mp hk
  rw [e k H.2 H.1 ne,zero_mul]

theorem matching {v : Ph K} (h : (Q K x).eval v=(Q K x).m0) :
    part K x (Q K x).b (fun i => Real.sin (jump K i v))+dCos K x (Q K x).c v=0 := by
  rw [←sub_eq_zero] at h
  rw [←h,part,dCos,←Finset.sum_add_distrib,Packet.eval,Packet.m0,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (Q K x).b i * Real.sin (jump K i v)+(Q K x).c i*Edge.Y (jump K i v)=
    (Q K x).c i*Real.cos (jump K i v)+(Q K x).b i*Real.sin (jump K i v)-(Q K x).c i
  unfold Edge.Y;ring

namespace Pivot
variable (p : Pivot K x)
theorem follow {v} (h : (Q K x).m1 v=0) :
    ∃ u, Packet.Speed u v ∧ Frame.onQ x u ∧
      ∀ i ∈ inds K x, i≠p.j → ∀ t : ℝ, jump K i (u t)=t*jump K i v := by
  have s := Frame.straight v
  have r := (Q K x).speed_ray s
  obtain ⟨δ,j,f⟩ := (Q K x).repairPath p.norm r (by decide : 0<1) r.j1
  rw [h,neg_zero] at j
  refine ⟨_,Packet.speed_add s j p.n,f,?_⟩
  intro i hi ne t
  simp [n,dual (netGrid hi),ne]

theorem single {m' : ℕ} {d} (z : kernelD K x d) (m : d p.j≠0)
    (B : ∀ l ∈ inds K x,l≠p.j → (Q K x).b l=0)
    (F : Frame K m' x) (A : ∀ v, (Q K x).eval v=(Q K x).m0 → F.P.eval v-F.P.m0=dCos K x d v) :
    F.constantP := by
  let q := Q K x
  have D (v) : dCos K x d v=d p.j*Edge.Y (jump K p.j v) :=
    partOne p.hj (fun k hk e => off z hk (B k hk e)) _
  have E (v) (h : q.eval v=q.m0) :
      q.b p.j*Real.sin (jump K p.j v)+dCos K x q.c v=0 := by
    have H := matching h
    rw [partOne p.hj B] at H
    exact H
  have t : q.m1 (T K)≠0 := by
    change part K x q.b (fun i => jump K i (T K))≠0
    rw [partOne p.hj B,jumpT (netGrid p.hj),mul_one];exact p.nz
  have U (i) (hi : i ∈ inds K x) (ne : i≠p.j) : q.c i=0 := by
    have h : q.m1 (step K i)=0 := (axis1 (c:=q.c) (b:=q.b) hi).trans (B i hi ne)
    obtain ⟨u,s,e⟩ := q.path p.norm h
    have j := s (jump K p.j)
    rw [dual (netGrid p.hj),ite_eq_right ne.symm] at j
    have Z := (F.part5 (F.transverse t) _ _ s e).down (k:=4) (by decide)
    have H := Z.scale (d p.j)⁻¹
    rw [mul_zero] at H
    have w : Sharp.Jet 4 (fun t => Edge.Y (jump K p.j (u t))) 0 :=
      H.congr (e.mono fun t ht => by rw [A _ ht,D,inv_mul_cancel_left₀ m])
    have J := (dCosJet s x q.c).scale (q.b p.j)⁻¹
    have R : sq K x q.c (step K i)=q.c i := axisSq hi
    rw [R] at J
    have b := Edge.singleton (h:=0) j J (by
      filter_upwards [e] with t ht
      have W := congrArg (fun a : ℝ => (q.b p.j)⁻¹*a) (E _ ht)
      simp only [mul_add,inv_mul_cancel_left₀ (show q.b p.j≠0 from p.nz),mul_zero,zero_mul,add_zero] at W ⊢
      exact W) w
    have v := (mul_eq_zero.mp b).resolve_left (inv_ne_zero p.nz)
    linarith
  let a := (q.b p.j)⁻¹*q.c p.j
  have G : Continuous (fun v => 2+(1+a^2)*Edge.Y (jump K p.j v)+2*a*0) :=
    continuous_const.add (continuous_const.mul
      ((Real.continuous_cos.comp (jump K p.j).continuous_of_finiteDimensional).sub continuous_const)) |>.add continuous_const
  have L := (G.tendsto 0).eventually_ne (b₂:=0) (by norm_num [Edge.Y])
  filter_upwards [L] with v l hv
  have r := E v hv
  rw [show dCos K x q.c v=q.c p.j*Edge.Y (jump K p.j v) from partOne p.hj U _] at r
  have W := congrArg (fun t : ℝ => (q.b p.j)⁻¹*t) r
  simp only [mul_add,inv_mul_cancel_left₀ (show q.b p.j≠0 from p.nz),mul_zero,←mul_assoc] at W
  have b := Edge.one a 0 (jump K p.j v) (by rw [add_zero];exact W)
  rw [zero_pow (by decide : 2≠0),neg_zero] at b
  apply sub_eq_zero.mp
  rw [A _ hv,D,(mul_eq_zero.mp b).resolve_left l,mul_zero]
end Pivot
end Exact
end

-- Source module PairX
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

namespace Pivot
variable (p : Pivot K x) {i : Wave}
theorem pairCase {d} (z : kernelD K x d) (m0 : d p.j≠0)
    (hi : i ∈ inds K x) (ij : i≠p.j) (g : (Q K x).b i≠0)
    (F : Frame K m x) (A : ∀ v, (Q K x).eval v=(Q K x).m0 → F.P.eval v-F.P.m0=dCos K x d v) :
    F.constantP := by
  let q := Q K x
  let a := p.a i
  have az : a≠0 := div_ne_zero (neg_ne_zero.mpr g) p.nz
  have B := fun l hl h1 h2 => p.sparse z m0 hi ij g (k:=l) hl h1 h2
  have D (v) : dCos K x d v=d p.j*Edge.D a (jump K i v) (jump K p.j v) := by
    change part K x d (fun k => Edge.Y (jump K k v))=_
    rw [partTwo p.hj hi ij (fun k hk e f => off z hk (B k hk e f))]
    have t : d i+a^2*d p.j=0 := p.test z hi ij
    rw [eq_neg_of_add_eq_zero_left t]
    unfold Edge.D;ring
  have E (v) (h : q.eval v=q.m0) :
      Real.sin (jump K p.j v)-a*Real.sin (jump K i v)+(q.b p.j)⁻¹*dCos K x q.c v=0 := by
    have H := matching h
    rw [partTwo p.hj hi ij B] at H
    change Real.sin _ - (-q.b i/q.b p.j)*_+_=_
    have N : q.b p.j≠0 := p.nz
    field_simp
    change q.b i*_+q.b p.j*_+dCos K x q.c v=0 at H
    linear_combination H
  have J {k} (Z : F.vanish k) {u v} (h : Packet.Speed u v) (e : Frame.onQ x u)
      (w : ∀ t, jump K i (u t)=t) : Sharp.Jet k (fun t => Edge.D a t (jump K p.j (u t))) 0 := by
    have H := (Z _ _ h e).scale (d p.j)⁻¹
    rw [mul_zero] at H
    exact H.congr (e.mono fun t ht => by rw [A _ ht,D,w,inv_mul_cancel_left₀ m0])
  have C (v) (hv : q.m1 v=0) (vi : jump K i v=1) (vj : jump K p.j v=a) :
      sq K x q.c v=0 := by
    obtain ⟨u,s,e,r⟩ := p.follow hv
    have w (t) : jump K i (u t)=t := by rw [r i hi ij,vi,mul_one]
    have j := s (jump K p.j)
    rw [vj] at j
    have b := Edge.cubic (h:=0) j ((dCosJet s x q.c).scale (q.b p.j)⁻¹) (by
      filter_upwards [e] with t ht
      simpa only [w,zero_mul,add_zero] using E _ ht) (J F.part3 s e w)
    have G := (mul_eq_zero.mp b).resolve_right (by intro h;apply az;linarith)
    have u' := (mul_eq_zero.mp G).resolve_left (inv_ne_zero p.nz)
    linarith
  let v := step K i+a • step K p.j
  have L : q.m1 v=0 := p.tang hi
  have vi : jump K i v=1 := by simp [v,dual (netGrid hi),ij]
  have vj : jump K p.j v=a := by simp [v,dual (netGrid p.hj),ij.symm]
  have base := C v L vi vj
  have supp (k) (hk : k ∈ inds K x) (ki : k≠i) (kj : k≠p.j) : q.c k=0 := by
    have R : q.m1 (step K k)=0 := (axis1 (c:=q.c) (b:=q.b) hk).trans (B k hk ki kj)
    have u := C (v+(1:ℝ) • step K k) (by rw [q.lin,L,R];ring)
      (by simp [vi,dual (netGrid hi),ki.symm]) (by simp [vj,dual (netGrid p.hj),kj.symm])
    unfold sq at u base
    rw [Packet.quad,base,axis2 hk,axisSq hk,show jump K k v=0 by simp [v,dual (netGrid hk),ki,kj]] at u
    linarith
  have G : q.c i+a^2*q.c p.j=0 :=
    (pairSq (c:=q.c) (b:=fun _ => 0) hi p.hj ij a).symm.trans base
  let b := (q.b p.j)⁻¹*q.c p.j
  have U (w) (h : q.eval w=q.m0) :
      Real.sin (jump K p.j w)-a*Real.sin (jump K i w)+
      b*Edge.D a (jump K i w) (jump K p.j w)+0=0 := by
    have t : dCos K x q.c w=q.c p.j*Edge.D a (jump K i w) (jump K p.j w) := by
      change part K x q.c (fun k => Edge.Y (jump K k w))=_
      rw [partTwo p.hj hi ij supp,eq_neg_of_add_eq_zero_left G]
      unfold Edge.D;ring
    have f := E _ h
    rw [t,←mul_assoc] at f
    rw [add_zero];exact f
  have a2 : a^2=1 := by
    by_cases t : q.m1 (T K)=0
    · change part K x q.b (fun k => jump K k (T K))=0 at t
      rw [partTwo p.hj hi ij B,jumpT (netGrid hi),jumpT (netGrid p.hj),mul_one,mul_one] at t
      have e : a=1 := (div_eq_iff (show q.b p.j≠0 from p.nz)).mpr (by linarith)
      rw [e,one_pow]
    obtain ⟨u,s,e,r⟩ := p.follow L
    have w (t) : jump K i (u t)=t := by rw [r i hi ij,vi,mul_one]
    have j := s (jump K p.j)
    rw [vj] at j
    have h := Edge.quartic (h:=b) j (by
      filter_upwards [e] with t ht
      simpa only [w] using U _ ht) ((J (F.part5 (F.transverse t)) s e w).lower (by decide))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ az))).symm
  have c : Continuous (fun w => Edge.B a b (jump K i w) (jump K p.j w)) := by
    have h := (jump K i).continuous_of_finiteDimensional
    have l := (jump K p.j).continuous_of_finiteDimensional
    unfold Edge.B Edge.Y
    fun_prop
  have r := (c.tendsto 0).eventually_ne (b₂:=0) (by norm_num [Edge.B,Edge.Y])
  filter_upwards [r] with w hw e
  have H := Edge.two _ _ _ _ _ (U _ e)
  simp only [a2,sub_self,mul_zero,zero_mul,add_zero] at H
  apply sub_eq_zero.mp
  rw [A _ e,D,(mul_eq_zero.mp H).resolve_left hw,mul_zero]
end Pivot

theorem Frame.separate (F : Frame K m x) (p : Pivot K x) : F.constantP := by
  obtain ⟨d,z,A⟩ := F.residual p
  by_cases m0 : d p.j=0
  · apply Eventually.of_forall
    intro v h
    apply sub_eq_zero.mp
    rw [A _ h]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases ne : i=p.j
    · rw [ne,m0,zero_mul]
    have w := p.test z hi ne
    rw [m0,mul_zero,add_zero] at w
    rw [w,zero_mul]
  by_cases b : ∀ l ∈ inds K x,l≠p.j → (Q K x).b l=0
  · exact p.single z m0 b F A
  push Not at b
  obtain ⟨i,hi,ij,g⟩ := b
  exact p.pairCase z m0 hi ij g F A
end Exact
end

-- Source module TraceX
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

def baseV (K : ℕ) (i : ↥(hole K)) : Ph K := fun j => if i=j then 1 else 0
theorem Frame.eigen (F : Frame K m x) : F.N.Eigen (baseV K) Finset.univ := by
  intro a ha
  have H := triMem ha
  let i : ↥(hole K) := ⟨a.1,H.1⟩
  let j : ↥(hole K) := ⟨a.2,H.2.1⟩
  let k : ↥(hole K) := ⟨a.1+a.2,H.2.2.1⟩
  have ij : i≠j := fun e => H.2.2.2.ne (congrArg (num K) (congrArg Subtype.val e))
  have ik : i≠k := by
    intro e
    have d : num K a.1=num K (a.1+a.2) := congrArg (num K) (congrArg Subtype.val e)
    rw [plusN] at d
    linarith [numPos H.2.1]
  have jk : j≠k := by
    intro e
    have d : num K a.2=num K (a.1+a.2) := congrArg (num K) (congrArg Subtype.val e)
    rw [plusN] at d
    linarith [numPos H.1]
  have W (u : ↥(hole K)) :
      (F.N.χ a (baseV K u))^2 = (if u=i then (1:ℝ) else 0)+(if u=j then 1 else 0)+(if u=k then 1 else 0) := by
    have d : F.N.χ a (baseV K u)=baseV K u i+baseV K u j-baseV K u k := triAct ha _
    rw [d]
    unfold baseV
    by_cases v : u=i
    · simp [v,ij,ik]
    by_cases w : u=j
    · simp [w,ij.symm,jk]
    by_cases z : u=k
    · norm_num [z,ik.symm,jk.symm]
    norm_num [v,w,z]
  simp_rw [W,Finset.sum_add_distrib]
  norm_num

theorem positiveTrace (p : Pivot K x) :
    0 < ∑ i, (lin (Q K x) (baseV K i))^2 := by
  by_contra! h
  let l := lin (Q K x)
  have z : ∑ i, (l (baseV K i))^2=0 := le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have w (i) : l (baseV K i)=0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z i (Finset.mem_univ _))
  have A : p.n=∑ i, p.n i • baseV K i := by
    ext j
    simp [Finset.sum_apply,baseV,smul_eq_mul,mul_ite]
  have d : l p.n=1 := (linE _ _).trans p.norm
  rw [A,map_sum] at d
  simp [w] at d
end Exact
end

-- Source module ContactXL
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem polyAvoid (a b c : ℝ) (nz : c≠0) :
    ∀ᶠ t : ℝ in small, a+t*b+t^2*c≠0 := by
  by_cases z : a=0
  · by_cases s : b=0
    · filter_upwards [self_mem_nhdsWithin] with t (p : 0<t)
      simp [z,s,nz,p.ne']
    have h : Tendsto (fun t : ℝ => b+t*c) small (𝓝 b) := by simpa using (smallId.mul_const c).const_add b
    filter_upwards [h.eventually_ne s,self_mem_nhdsWithin] with t ht (p : 0<t)
    rw [z,show (0:ℝ)+t*b+t^2*c=t*(b+t*c) by ring]
    exact mul_ne_zero p.ne' ht
  have h : Tendsto (fun t : ℝ => a+t*b+t^2*c) small (𝓝 a) := by
    simpa using ((smallId.mul_const b).const_add a).add ((smallId.pow 2).mul_const c)
  exact h.eventually_ne z

def Generic (K : ℕ) (x : NS.Field) :=
  ∀ v, (Q K x).m1 v=0 → ∃ y, ∀ᶠ t : ℝ in small,
    (Q K x).m1 (v+t • y)=0 ∧ (Q K x).Contact (T K) (v+t • y)

theorem Frame.genericDone (F : Frame K m x) (p : Pivot K x) (g : Generic K x) : doneAt K x := by
  have h := F.separate p
  apply F.finish h
  have d : F.N.RegularData K m x (baseV K) Finset.univ (lin (Q K x)) p.n := by
    apply F.N.data (Q K x) (T:=T K) ((linE _ _).trans p.norm) (fun v => (linE _ _).symm)
      (fun i hi => symT hi) (F.carries h) _ F.eigen (positiveTrace p)
    simp only [linE]
    exact g
  exact F.N.normal (scheme K F.a F.d) d F.flat

theorem balancedAlt (p : Pivot K x) (t : (Q K x).m1 (T K)=0) :
    Generic K x ∨ (∃ κ, ∀ i ∈ inds K x, (Q K x).c i=κ*(Q K x).b i) ∧
      kernelD K x (Q K x).b := by
  let q := Q K x
  let r := q.diff (T K)
  by_cases n : ∃ w, q.m1 w=0 ∧ r.m1 w≠0
  · obtain ⟨w,W,b⟩ := n
    left
    intro v hv
    refine ⟨w,?_⟩
    have H : ∀ᶠ s in small, -q.m0/2+r.m1 v+s*r.m1 w≠0 := by
      by_cases a : -q.m0/2+r.m1 v=0
      · filter_upwards [self_mem_nhdsWithin] with s (u : 0<s)
        rw [a,zero_add];exact mul_ne_zero u.ne' b
      have g : Tendsto (fun s : ℝ => -q.m0/2+r.m1 v+s*r.m1 w) small (𝓝 (-q.m0/2+r.m1 v)) :=
        by simpa using (smallId.mul_const (r.m1 w)).const_add (-q.m0/2+r.m1 v)
      exact g.eventually_ne a
    filter_upwards [H] with s hs
    refine ⟨by rw [Packet.lin,hv,W,mul_zero,add_zero],q.linear_contact (oneT K x) t ?_⟩
    rw [Packet.lin,←add_assoc];exact hs
  push Not at n
  let κ := q.c p.j/q.b p.j
  have prop (i) (hi : i ∈ inds K x) : q.c i=κ*q.b i := by
    have D (l) (hl : l ∈ inds K x) : r.m1 (step K l)= -q.c l := by
      have H : r.m1 (step K l)= -q.c l*jump K l (T K) :=
        axis1 (c:=r.c) (b:=r.b) hl
      rw [H,jumpT (netGrid hl),mul_one]
    have a := n _ (p.tang hi)
    rw [r.lin,D _ hi,D _ p.hj] at a
    change -q.c i+(-q.b i/q.b p.j)*(-q.c p.j)=0 at a
    unfold κ
    linear_combination -a
  by_cases z : kernelD K x q.b
  · exact .inr ⟨⟨κ,prop⟩,z⟩
  unfold kernelD at z
  push Not at z
  obtain ⟨w,W,b⟩ := z
  left
  intro v hv
  refine ⟨w,?_⟩
  let s := q.realPart
  have u : s.m2 w w≠0 := b
  filter_upwards [polyAvoid (s.m2 v v) (2*s.m2 v w) (s.m2 w w) u] with a ha
  refine ⟨by rw [Packet.lin,hv,W,mul_zero,add_zero],q.quadratic_contact (oneT K x) t κ prop ?_⟩
  rw [Packet.quad,show 2*a*q.realPart.m2 v w=a*(2*q.realPart.m2 v w) by ring]
  exact ha
end Exact
end

-- Source module RigidityXL
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem eqNear (i j : Wave) (κ : ℝ) :
    ∀ᶠ v : Ph K in 𝓝 0, Real.sin (jump K j v)-Real.sin (jump K i v)+
      κ*(Edge.Y (jump K j v)-Edge.Y (jump K i v))=0 → jump K j v=jump K i v := by
  let f := fun t => Real.sin t+κ*(Real.cos t-1)
  have D : HasFDerivAt f (ContinuousLinearMap.id ℝ ℝ) 0 := by
    have d := (hasFDerivAt_id (𝕜:=ℝ) (0:ℝ))
    simpa [f,id_eq] using! d.sin.add ((d.cos.sub_const 1).const_smul κ)
  have A : AnalyticAt ℝ f 0 := (Real.analyticAt_sin).add (analyticAt_const.mul
    (Real.analyticAt_cos.sub analyticAt_const))
  obtain ⟨g,_,_,l,_⟩ := inverse (by simp [f]) A D
  have E (a : Wave) : Tendsto (jump K a) (𝓝 0) (𝓝 0) := by
    simpa using (jump K a).continuous_of_finiteDimensional.tendsto 0
  filter_upwards [(E i).eventually l,(E j).eventually l] with v u w h
  have t : f (jump K j v)=f (jump K i v) := by
    unfold Edge.Y at h
    unfold f;linarith
  exact w.symm.trans ((congrArg g t).trans u)

namespace Frame
theorem exceptional (F : Frame K m x) (p : Pivot K x) (t : (Q K x).m1 (T K)=0)
    (κ : ℝ) (h : ∀ i ∈ inds K x, (Q K x).c i=κ*(Q K x).b i)
    (z : kernelD K x (Q K x).b) : doneAt K x := by
  let q := Q K x
  have nz (i) (hi : i ∈ inds K x) : q.b i≠0 := by
    intro w
    have c := (alive hi).resolve_right (not_not.mpr w)
    exact c ((h i hi).trans (by rw [show (Q K x).b i=0 from w,mul_zero]))
  change part K x q.b (fun i => jump K i (T K))=0 at t
  obtain ⟨i,hi,ne⟩ : ∃ i ∈ inds K x, i≠p.j := by
    by_contra! no
    rw [partOne p.hj (fun k hk e => (e (no k hk)).elim),jumpT (netGrid p.hj),mul_one] at t
    exact p.nz t
  have off (l) (hl : l ∈ inds K x) (u : l≠i) (v : l≠p.j) : False :=
    nz l hl (p.sparse z p.nz hi ne (nz i hi) hl u v)
  rw [partTwo p.hj hi ne (fun k hk e d => (off k hk e d).elim),jumpT (netGrid hi),
    jumpT (netGrid p.hj),mul_one,mul_one] at t
  have b := eq_neg_of_add_eq_zero_left t
  filter_upwards [F.separate p,eqNear (K:=K) i p.j κ] with v C E hv
  have y := matching hv
  change part K x q.b _ + part K x q.c (fun k => Edge.Y (jump K k v))=0 at y
  rw [partTwo p.hj hi ne (fun k hk e d => (off k hk e d).elim),
    partTwo p.hj hi ne (fun k hk e d => (off k hk e d).elim),
    show q.c i=κ*q.b i from h i hi,show q.c p.j=κ*q.b p.j from h p.j p.hj,b] at y
  have eq : jump K p.j v=jump K i v := by
    apply E
    apply (mul_eq_zero.mp (show q.b p.j*(Real.sin (jump K p.j v)-Real.sin (jump K i v)+κ*(Edge.Y (jump K p.j v)-Edge.Y (jump K i v)))=0 from ?_)).resolve_left p.nz
    linear_combination y
  have g : fixed x (v+(-jump K i v) • T K) := by
    intro l hl
    have r : jump K l v=jump K i v := by
      by_cases a : l=i
      · rw [a]
      by_cases d : l=p.j
      · rw [d,eq]
      exact (off l hl a d).elim
    rw [map_add,map_smul,smul_eq_mul,jumpT (netGrid hl),r];ring
  have w := F.component_zero g
  rw [F.freeT] at w
  rw [F.sum,F.center,C hv,w,F.nZero]

theorem rigidity (F : Frame K m x) : doneAt K x := by
  by_cases c : critical K x
  · exact criticalDone c F
  unfold critical at c
  push Not at c
  obtain ⟨j,h,n⟩ := c
  let p : Pivot K x := ⟨j,h,n⟩
  by_cases t : (Q K x).m1 (T K)=0
  · rcases balancedAlt p t with g|⟨⟨κ,b⟩,z⟩
    · exact F.genericDone p g
    exact F.exceptional p t κ b z
  exact F.finish (F.separate p) (F.transverse t)
end Frame

theorem physicalCoverage (hx : Initial K x) (hm : 12≤m) : Coverage K m hx :=
  coverageBy hx hm Frame.rigidity

end Exact
end

-- Source module SpectrumXL
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

theorem flatWidth (hx : Initial K x) {r : ℝ} (gt : 5<r)
    (wRate : ∀ w : ℝ → ℝ, (∀ t, IsGreatest {z | Ach K m ∅ x t z} (w t)) → Rate w r) :
    Flat K m ∅ x := by
  obtain ⟨w,mx,_⟩ := widthLaw hx m ∅
  obtain ⟨l,L,_,p,R⟩ := wRate w mx
  intro C c ε e
  have M : Tendsto (fun t : ℝ => C*t) small small := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun t : ℝ => C*t) by fun_prop).tendsto (0 : ℝ)).mono_left
        (show small ≤ 𝓝 0 from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t (t0 : 0<t)
    exact mul_pos c t0
  have g : 0<r-5 := sub_pos.mpr gt
  have Z : Tendsto (fun t : ℝ => L*C^r*t^(r-5)) small (𝓝 0) := by
    have d := Real.continuousAt_rpow_const 0 (r-5) (.inr g.le)
    simpa [Real.zero_rpow g.ne'] using ((d.const_mul (L*C^r)).tendsto.mono_left
      (show small ≤ 𝓝 0 from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin,M.eventually R,Z.eventually (gt_mem_nhds e)]
    with t (t0 : 0<t) ht ht' y hy
  refine ((mx _).2 (reached y hy)).trans (ht.2.trans ?_)
  rw [Real.mul_rpow c.le t0.le,←mul_assoc]
  have z : L*C^r*t^(r-5)<ε := ht'
  rw [Real.rpow_sub t0,←mul_div_assoc,show t^(5:ℝ)=t^(5:ℕ) by norm_cast] at z
  exact ((div_lt_iff₀ (by positivity)).mp z).le

theorem flatConstant (hx : Initial K x) (f : Flat K m ∅ x) :
    ∀ᶠ y in 𝓝 (base ∅ hx), rawT y.state=rawT x := by
  obtain ⟨c,b,a,d,e⟩ := splitR hx
  have W := Frame.rigidity (K:=K) (m:=m) (x:=x) ⟨hx,f,c,b,a,d,e⟩
  filter_upwards [liftBack hx,(liftSmall hx).eventually W] with y H' W'
  have M := (rotMatch hx (lift y)).mp (by rw [←H'];simpa only [Finset.coe_empty] using y.agrees)
  rw [H']
  exact W' ((constraint K x _).mp M)

theorem boundedOrder (hx : Initial K x) (m : ℕ) :
    (∀ᶠ y in 𝓝 (base ∅ hx), rawT y.state=rawT x) ∨ ∃ n, n≤5 ∧ OrderAt K m x n := by
  rcases order hx m with h|⟨n,k⟩
  · exact .inl h
  by_cases b : n≤5
  · exact .inr ⟨n,b,k⟩
  have t : 5<(n:ℝ) := by exact_mod_cast lt_of_not_ge b
  exact .inl (flatConstant hx (flatWidth hx t k.2.2))

theorem support_to_coverage (hx : Initial K x) (m : ℕ) : Coverage K m hx := by
  rcases boundedOrder hx m with h|⟨n,b,_,⟨f,c,s,j,z⟩,_⟩
  · exact .inl h
  exact .inr (.inl ⟨f,n,c,z,j,.inl ⟨b,s⟩⟩)

theorem ceiling (hv : 0<ν) (hm : 12≤m) (hx : Initial K x) {r : ℝ}
    (hr : ForecastRate K m ν ∅ x r) : r≤5 :=
  upper_of_coverage hv hm hx (support_to_coverage hx m) hr

theorem upperDirect (hv : 0<ν) (hm : 12≤m) (hx : Initial K x) {r : ℝ}
    (hr : ForecastRate K m ν ∅ x r) : r≤5 :=
  Sharp.reduce hv hm hx (flatConstant hx) hr

def five (r : ℝ) := r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5

theorem necessity (hv : 0<ν) (hm : 12≤m) (hx : Initial K x) {r : ℝ}
    (hr : ForecastRate K m ν ∅ x r) : five r := by
  obtain ⟨n,p,rfl⟩ := integer hv hm hx hr
  have h : n≤5 := by exact_mod_cast ceiling hv hm hx hr
  interval_cases n <;> norm_num [five]

theorem centerClassification (hv : 0<ν) (hm : 12≤m) (hx : Initial K x) :
    (ExactOne K m ν ∅ x ∧ ∀ r, ¬ForecastRate K m ν ∅ x r) ∨
    (¬ExactOne K m ν ∅ x ∧ ∃! r, five r ∧ ForecastRate K m ν ∅ x r) := by
  rcases boundedOrder hx m with h|⟨n,_,_,_,w⟩
  · have g := exactNear hv hm hx h
    exact .inl ⟨g,fun _ e => disjointRate e g⟩
  have g := viaWidth hv hm hx ∅ n w
  exact .inr ⟨disjointRate g,n,⟨necessity hv hm hx g,g⟩,fun _ e => uniqueRate e.2 g⟩

theorem maximum (hv : 0<ν) (hm : 12≤m) :
    IsGreatest {r | ∃ K x, Initial K x ∧ ForecastRate K m ν ∅ x r} 5 :=
  sharp_if_covered hv hm (fun _ _ h => support_to_coverage h m)

theorem classification (hv : 0<ν) (hm : 12≤m) (r : ℝ) :
    ((∃ (K : ℕ) (x : NS.Field), Initial K x ∧ ForecastRate K m ν ∅ x r) ↔
       r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5) ∧
    ((∃ x, Initial 4 x ∧ ForecastRate 4 m ν ∅ x r) ↔
       r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5) ∧
    ((∃ (K : ℕ) (J : Finset Key) (x : NS.Field), Initial K x ∧ ForecastRate K m ν J x r) ↔
       ∃ p q : ℕ, 0<q ∧ q≤p ∧ r=(p:ℝ)/q) := by
  refine ⟨⟨?_,fun h => ⟨4,allFive hv hm r h⟩⟩,⟨?_,allFive hv hm r⟩,XU.spectrum hv hm r⟩
  · rintro ⟨K,x,h,e⟩
    exact necessity hv hm h e
  rintro ⟨x,h,e⟩
  exact necessity hv hm h e

end Exact
end

-- Source module BandXL
noncomputable section
namespace Exact
open Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
open XL XL.Link Anchor XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

variable {D : ℕ} {r : ℝ}
theorem resize (hx : Initial K x) (le : K≤D) : Initial D x := by
  refine ⟨hx.1,hx.2.1,?_⟩
  intro p h
  exact hx.2.2 _ (fun g => h ⟨g.1.trans le,g.2.trans le⟩)

theorem sameAlphabet (hx : Initial K x) (hy : Initial D x) (J : Finset Key) (m) (ν d h) :
    {k | admitsAt K m ν J x d h k}={k | admitsAt D m ν J x d h k} := by
  have E {A : ℕ} {u : NS.Field} (H : Initial A x) (G : RealField u) (Z : u 0=0)
      (M : Match ↑J u x) : Initial A u := by
    refine ⟨G,Z,?_⟩
    intro p hp
    exact norm_eq_zero.mp ((M.1 p).trans (by rw [H.2.2 p hp,norm_zero]))
  ext k
  constructor
  · rintro ⟨book,B⟩
    exact ⟨book,fun u t a b s => B u (E hx t.1 t.2.1 b) a b s⟩
  rintro ⟨book,B⟩
  exact ⟨book,fun u t a b s => B u (E hy t.1 t.2.1 b) a b s⟩

theorem sameRate (hx : Initial K x) (hy : Initial D x) (J : Finset Key) (m) (ν r) :
    ForecastRate K m ν J x r ↔ ForecastRate D m ν J x r := by
  unfold ForecastRate
  simp_rw [sameAlphabet hx hy J m ν]

theorem fixedBand (hv : 0<ν) (hm : 12≤m) (hK : 4≤K) (r : ℝ) :
    (∃ x, Initial K x ∧ ForecastRate K m ν ∅ x r) ↔
      r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by
  constructor
  · rintro ⟨x,h,e⟩
    exact necessity hv hm h e
  intro h
  obtain ⟨x,hx,H⟩ := allFive hv hm r h
  have u := resize hx hK
  exact ⟨x,u,(sameRate hx u ∅ m ν r).mp H⟩

theorem zeroCenter (hv : 0<ν) (hm : 12≤m) (K : ℕ) (J : Finset Key) :
    Initial K (0:NS.Field) ∧ ExactOne K m ν J (0:NS.Field) := by
  have h : Initial K (0:NS.Field) := ⟨fun p => by simp,rfl,fun _ _ => rfl⟩
  refine ⟨h,exactNear hv hm h ?_⟩
  apply Eventually.of_forall
  intro y
  have E : y.state=0 := by
    funext p
    exact norm_eq_zero.mp (by simpa using y.agrees.1 p)
  rw [E]

theorem fourFails (hv : 0<ν) (hm : 12≤m) (hK : 4≤K) :
    ¬∀ x, Initial K x → ∀ r, ForecastRate K m ν ∅ x r → r≤4 := by
  obtain ⟨x,h,e⟩ := (fixedBand hv hm hK 5).mpr (by norm_num)
  intro w
  exact (by norm_num : ¬(5:ℝ)≤4) (w x h _ e)

theorem paidSeparation (hv : 0<ν) (hm : 12≤m) (r : ℝ)
    (w : ∃ p q : ℕ, 0<q ∧ q≤p ∧ r=(p:ℝ)/q) (out : ¬five r) :
    (∀ K x, Initial K x → ¬ForecastRate K m ν ∅ x r) ∧
    ∃ (K : ℕ) (J : Finset Key) (x : NS.Field), J.Nonempty ∧ Initial K x ∧ ForecastRate K m ν J x r := by
  have no (K x) (i : Initial K x) (h : ForecastRate K m ν ∅ x r) : False := out (necessity hv hm i h)
  obtain ⟨k,j,y,i,h⟩ := (classification hv hm r).2.2.mpr w
  refine ⟨no,k,j,y,Finset.ne_empty_iff_nonempty.mp ?_,i,h⟩
  rintro rfl
  exact no _ _ i h
end Exact
end
