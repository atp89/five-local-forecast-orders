module

public import FiveRates
public import FiveWitness
public import FiveDesign

@[expose] public section

-- Source module FifthBridge
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}

/-- Uniform o(d^5) on the full fiber, including every bounded-speed path. -/
def Flat (K m : ℕ) (J : Finset Key) (x : NS.Field) :=
  ∀ C : ℝ, 0<C → ∀ ε : ℝ, 0<ε → ∀ᶠ t in small, ∀ y : Shell K J x,
    Sob m (C*t) (y.state-x) → |rawT y.state-rawT x| ≤ ε*t^5

theorem flat_of_gt {r : ℝ} (hv : 0<ν) (hm : 12≤m) (hx : Initial K x)
    (fr : ForecastRate K m ν J x r) (gt : 5<r) : Flat K m J x := by
  obtain ⟨w,mx,h|⟨a,b,_,_,rate,_⟩⟩ := widthLaw hx m J
  · obtain ⟨t,t0,H⟩ := (h.and (show ∀ᶠ t in small, 0<t from self_mem_nhdsWithin)).exists
    exact (disjointRate fr (jetOne hv hm hx H (fun y hy =>
      sub_eq_zero.mp (abs_nonpos_iff.mp (((mx t).2 (reached y hy)).trans_eq t0))))).elim
  have E := uniqueRate fr (viaWidth hv hm hx J ((a:ℝ)/b) (by
    intro w' mx'
    have h : w'=w := funext fun t => (mx' t).unique (mx t)
    exact h.symm ▸ rate))
  rw [←E] at rate
  obtain ⟨l,L,_,p,R⟩ := rate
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

theorem reduce (hv : 0<ν) (hm : 12≤m) (hx : Initial K x)
    (criterion : Flat K m J x → ∀ᶠ u in 𝓝 (base J hx), rawT u.state=rawT x)
    {r : ℝ} (hr : ForecastRate K m ν J x r) : r ≤ 5 := by
  by_contra! h
  exact disjointRate hr (exactNear hv hm hx (criterion (flat_of_gt hv hm hx hr h)))
end Sharp
end

-- Source module HarmonicFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
abbrev Form (V : Type) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] ℝ
structure Packet (V A : Type) [AddCommGroup V] [Module ℝ V] where
  s : Finset A
  χ : A → Form V
  c : A → ℝ
  b : A → ℝ

namespace Packet
variable (p : Packet V A)
def eval (x : V) := ∑ a ∈ p.s, (p.c a*Real.cos (p.χ a x)+p.b a*Real.sin (p.χ a x))
def m0 := ∑ a ∈ p.s, p.c a
def m1 (x : V) := ∑ a ∈ p.s, p.b a*p.χ a x
def m2 (x y : V) := ∑ a ∈ p.s, p.c a*p.χ a x*p.χ a y
def m3 (x y z : V) := ∑ a ∈ p.s, p.b a*p.χ a x*p.χ a y*p.χ a z
def zero3 : Prop := p.m0=0 ∧ (∀ x, p.m1 x=0) ∧ (∀ x, p.m2 x x=0) ∧ ∀ x, p.m3 x x x=0

theorem lin (x y : V) (t : ℝ) :
    p.m1 (x+t • y)=p.m1 x+t*p.m1 y := by
  simp only [m1,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp;ring
theorem quad (x y : V) (t : ℝ) :
    p.m2 (x+t • y) (x+t • y)=p.m2 x x+2*t*p.m2 x y+t^2*p.m2 y y := by
  simp only [m2,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp;ring
theorem cube (x y : V) (t : ℝ) :
    p.m3 (x+t • y) (x+t • y) (x+t • y)=p.m3 x x x+3*t*p.m3 x x y+3*t^2*p.m3 x y y+t^3*p.m3 y y y := by
  simp only [m3,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp;ring

variable {E : I → V} {d : Finset I}
def Eigen (E : I → V) (d : Finset I) := ∀ a ∈ p.s, ∑ i ∈ d, (p.χ a (E i))^2 = (3:ℝ)
theorem trace2 (h : p.Eigen E d) :
    ∑ i ∈ d, p.m2 (E i) (E i)=3*p.m0 := by
  unfold m2 m0
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← h a ha,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem trace3 (h : p.Eigen E d) (v : V) :
    ∑ i ∈ d, p.m3 v (E i) (E i)=3*p.m1 v := by
  unfold m3 m1
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← h a ha,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
variable {L : Form V} {n : V}
theorem tangent (hn : L n=1) (x : V) : L (x-L x • n)=0 := by
  simp [hn]
theorem lift2 (hn : L n=1) (t : ∀ x, L x=0 → p.m2 x x=0)
    (u : ∀ x, L x=0 → p.m2 x n=0) (v : V) :
    p.m2 v v=(L v)^2*p.m2 n n := by
  have g := p.quad (v-L v • n) n (L v)
  rw [sub_add_cancel,t _ (tangent hn _),u _ (tangent hn _)] at g
  simpa using g
theorem kill2 (hn : L n=1) (h : p.Eigen E d) (pos : 0<∑ i ∈ d, L (E i)^2) (z : p.m0=0)
    (t : ∀ x, L x=0 → p.m2 x x=0) (u : ∀ x, L x=0 → p.m2 x n=0) (v : V) :
    p.m2 v v=0 := by
  have g := p.trace2 h
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ d) => p.lift2 hn t u (E i))] at g
  rw [←Finset.sum_mul,z,mul_zero] at g
  rw [p.lift2 hn t u,(mul_eq_zero.mp g).resolve_left pos.ne',mul_zero]
theorem lift3 (hn : L n=1) (t : ∀ x, L x=0 → p.m3 x x x=0)
    (u : ∀ x, L x=0 → p.m3 x x n=0) (v : V) :
    p.m3 v v v=(L v)^2*(3*p.m3 v n n-2*L v*p.m3 n n n) := by
  have g := p.cube (v-L v • n) n (L v)
  rw [sub_add_cancel,t _ (tangent hn _),u _ (tangent hn _)] at g
  have a : p.m3 (v-L v • n) n n=p.m3 v n n-L v*p.m3 n n n := by
    simp only [m3,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp;ring
  rw [a] at g
  rw [g];ring
theorem kill3 (hn : L n=1) (h : p.Eigen E d) (pos : 0<∑ i ∈ d, L (E i)^2) (z : ∀ x, p.m1 x=0)
    (t : ∀ x, L x=0 → p.m3 x x x=0) (u : ∀ x, L x=0 → p.m3 x x n=0) (v : V) :
    p.m3 v v v=0 := by
  have A (x y : V) : p.m3 (x+y) n n=p.m3 x n n+p.m3 y n n := by
    simp only [m3,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp;ring
  have B (x y : V) : p.m3 (x-y) n n=p.m3 x n n-p.m3 y n n := by
    simp only [m3,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp;ring
  have core (x y : V) (hx : L x=0) : p.m3 x y y = L y^2*p.m3 x n n := by
    have e := p.cube x y 1
    have f := p.cube x y (-1)
    rw [one_smul,p.lift3 hn t u (x+y),map_add,hx,A,t x hx] at e
    rw [neg_smul,one_smul,←sub_eq_add_neg,p.lift3 hn t u (x-y),map_sub,hx,B,t x hx] at f
    linear_combination -(e+f)/6
  have vanish (x : V) (hx : L x=0) : p.m3 x n n=0 := by
    have g := p.trace3 h x
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ d) => core x (E i) hx)] at g
    rw [←Finset.sum_mul,z,mul_zero] at g
    exact (mul_eq_zero.mp g).resolve_left pos.ne'
  have allv (x : V) : p.m3 x n n=L x*p.m3 n n n := by
    have e := vanish _ (tangent hn x)
    rw [B] at e
    rw [sub_eq_zero.mp e]
    simp only [m3,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp;ring
  have core' (y : V) : p.m3 n y y=L y^2*p.m3 n n n := by
    have e := p.cube n y 1
    have f := p.cube n y (-1)
    rw [one_smul,p.lift3 hn t u (n+y),allv,map_add,hn] at e
    rw [neg_smul,one_smul,←sub_eq_add_neg,p.lift3 hn t u (n-y),allv,map_sub,hn] at f
    linear_combination -(e+f)/6
  have g := p.trace3 h n
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ d) => core' (E i))] at g
  rw [←Finset.sum_mul,z,mul_zero] at g
  rw [p.lift3 hn t u,allv,(mul_eq_zero.mp g).resolve_left pos.ne']
  ring
end Packet
end Sharp
end

-- Source module TaylorFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]

def Jet (n : ℕ) (f : ℝ → ℝ) (c : ℝ) := Tendsto (fun t => f t/t^n) small (𝓝 c)
variable {r s : ℝ} {a b : ℝ → ℝ} {n k : ℕ}
theorem smallId : Tendsto (fun t : ℝ => t) small (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
theorem Jet.unique (h : Jet n a r) (g : Jet n a s) : r=s := tendsto_nhds_unique h g
theorem Jet.congr (h : Jet n a r) (e : ∀ᶠ t in small, a t=b t) : Jet n b r :=
  Tendsto.congr' (e.mono fun t q => by simp only [q]) h
theorem Jet.add (h : Jet n a r) (g : Jet n b s) : Jet n (fun t => a t+b t) (r+s) := by
  unfold Jet at *;simpa only [add_div] using h.add g
theorem Jet.sub (h : Jet n a r) (g : Jet n b s) : Jet n (fun t => a t-b t) (r-s) := by
  unfold Jet at *;simpa only [sub_div] using h.sub g
theorem Jet.scale (h : Jet n a r) (c : ℝ) : Jet n (fun t => c*a t) (c*r) := by
  unfold Jet at *;simpa only [mul_div_assoc] using h.const_mul c
theorem Jet.times (h : Jet n a r) (g : Jet k b s) : Jet (n+k) (fun t => a t*b t) (r*s) := by
  unfold Jet at *;simpa only [pow_add,div_mul_div_comm] using h.mul g
theorem Jet.lower (h : Jet n a r) (e : k<n) : Jet k a 0 := by
  unfold Jet at *
  have g := h.mul (smallId.pow (n-k))
  rw [zero_pow (by omega : n-k≠0),mul_zero] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with t (p : 0<t)
  conv_lhs => lhs;rhs;rw [show n=n-k+k by omega,pow_add]
  field_simp
theorem Jet.down (h : Jet n a 0) (e : k≤n) : Jet k a 0 := by
  rcases e.eq_or_lt with rfl|u
  · exact h
  exact h.lower u
theorem Jet.sum (s : Finset I) (f : I → ℝ → ℝ) (c : I → ℝ)
    (h : ∀ i ∈ s, Jet n (f i) (c i)) : Jet n (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, c i) := by
  unfold Jet at *
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum s h
theorem Jet.bound (h : Jet n b 0) (e : ∀ᶠ t in small, |a t| ≤ b t) : Jet n a 0 := by
  unfold Jet at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun t => -(b t/t^n)) small (𝓝 0) by simpa using h.neg) h
  · filter_upwards [e,self_mem_nhdsWithin] with t ht (p : 0<t)
    rw [←neg_div];exact div_le_div_of_nonneg_right (abs_le.mp ht).1 (by positivity)
  filter_upwards [e,self_mem_nhdsWithin] with t ht (p : 0<t)
  exact div_le_div_of_nonneg_right (abs_le.mp ht).2 (by positivity)
theorem Jet.power (h : Jet 1 a r) (n : ℕ) : Jet n (fun t => a t ^ n) (r^n) := by
  unfold Jet at *;simp only [pow_one] at h
  simpa only [div_pow] using h.pow n
theorem Jet.abs (h : Jet 1 a r) : Jet 1 (fun t => |a t|) |r| := by
  unfold Jet at *
  apply h.abs.congr'
  filter_upwards [self_mem_nhdsWithin] with t (p : 0<t)
  simp [abs_div,abs_of_pos p]
theorem Jet.smallAbs (h : Jet 1 a r) : ∀ᶠ t in small, |a t| ≤ 1 := by
  have g : Tendsto a small (𝓝 0) := by simpa [Jet] using h.lower (k:=0) (by decide)
  exact (g.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))).mono fun _ e => e.le
theorem Jet.cosine (h : Jet 1 a r) :
    Jet 3 (fun t => Real.cos (a t) - (1 - (a t)^2/2)) 0 := by
  have g := ((h.abs.power 4).scale (5/96)).lower (k:=3) (by decide)
  apply g.bound
  filter_upwards [h.smallAbs] with t ht
  rw [mul_comm];exact Real.cos_bound ht
theorem Jet.sine (h : Jet 1 a r) :
    Jet 3 (fun t => Real.sin (a t) - (a t - (a t)^3/6)) 0 := by
  have g := ((h.abs.power 5).scale (1/100)).lower (k:=3) (by decide)
  apply g.bound
  filter_upwards [h.smallAbs] with t ht
  rw [one_div,inv_mul_eq_div];exact Real.sin_bound ht
theorem Jet.sin3 (h : Jet 1 a r) :
    Jet 3 (fun t => Real.sin (a t)-a t) (-(r^3)/6) := by
  have e := h.sine.sub ((h.power 3).scale (1/6))
  rw [show (0:ℝ)-1/6*r^3= -(r^3)/6 by ring] at e
  exact e.congr (Eventually.of_forall fun t => by ring)
theorem Jet.cos2 (h : Jet 1 a r) :
    Jet 2 (fun t => Real.cos (a t)-1) (-(r^2)/2) := by
  have e := (h.cosine.lower (k:=2) (by decide)).sub ((h.power 2).scale (1/2))
  rw [show (0:ℝ)-1/2*r^2= -(r^2)/2 by ring] at e
  exact e.congr (Eventually.of_forall fun t => by ring)
theorem Jet.sin1 (h : Jet 1 a r) : Jet 1 (fun t => Real.sin (a t)) r := by
  have e := (h.sin3.lower (k:=1) (by decide)).add h
  simpa using e
end Sharp
end

-- Source module PathsFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Packet
variable (p : Packet V A)

def Ray (u : ℝ → V) (x : V) := ∀ a ∈ p.s, Jet 1 (fun t => p.χ a (u t)) (p.χ a x)
def diff (n : V) : Packet V A :=
  ⟨p.s,p.χ,fun a => p.b a*p.χ a n,fun a => -p.c a*p.χ a n⟩
variable {p} {u : ℝ → V} {x : V}

theorem Ray.j3 (h : p.Ray u x) :
    Jet 3 (fun t => p.eval (u t)-p.m0-p.m1 (u t)+p.m2 (u t) (u t)/2) (-(p.m3 x x x)/6) := by
  unfold eval m0 m1 m2 m3
  simp only [Finset.sum_div,←Finset.sum_neg_distrib, neg_div,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Jet.sum
  intro i hi
  have g := ((h i hi).cosine.scale (p.c i)).add ((h i hi).sin3.scale (p.b i))
  rw [show p.c i*0+p.b i*(-(p.χ i x ^3)/6)= -(p.b i*p.χ i x*p.χ i x*p.χ i x/6) by ring] at g
  exact g.congr (Eventually.of_forall fun t => by ring)
theorem Ray.j2 (h : p.Ray u x) :
    Jet 2 (fun t => p.eval (u t)-p.m0-p.m1 (u t)) (-p.m2 x x/2) := by
  have g : Jet 2 (fun t => p.m2 (u t) (u t)) (p.m2 x x) := by
    unfold m2
    exact Jet.sum _ (fun i t => p.c i*p.χ i (u t)*p.χ i (u t)) _ fun i hi =>
      ((h i hi).scale _).times (h i hi)
  have f := (h.j3.lower (k:=2) (by decide)).sub (g.scale (1/2))
  rw [show 0-1/2*p.m2 x x= -p.m2 x x/2 by ring] at f
  exact f.congr (Eventually.of_forall fun t => by ring)
theorem Ray.j1 (h : p.Ray u x) :
    Jet 1 (fun t => p.eval (u t)-p.m0) (p.m1 x) := by
  have g : Jet 1 (fun t => p.m1 (u t)) (p.m1 x) := by
    unfold m1
    exact Jet.sum _ (fun i t => p.b i*p.χ i (u t)) _ fun i hi => (h i hi).scale _
  simpa using (h.j2.lower (k:=1) (by decide)).add g
theorem Ray.z0 (h : p.Ray u x) (g : Jet 0 (fun t => p.eval (u t)) 0) : p.m0=0 := by
  have f := (h.j1.lower (k:=0) (by decide))
  have c : Jet 0 (fun _ => p.m0) p.m0 := by simp [Jet]
  have z := f.unique (g.sub c)
  linarith
theorem Ray.z1 (h : p.Ray u x) (g : Jet 1 (fun t => p.eval (u t)) 0) : p.m1 x=0 := by
  exact h.j1.unique (by simpa [h.z0 (g.lower (by decide))] using g)
theorem Ray.z2 (h : p.Ray u x) (g : Jet 2 (fun t => p.eval (u t)) 0)
    (e : ∀ v, p.m1 v=0) : p.m2 x x=0 := by
  have a := h.j2
  simp only [e,h.z0 (g.lower (by decide)),sub_zero] at a
  linarith [a.unique g]
theorem Ray.z3 (h : p.Ray u x) (g : Jet 3 (fun t => p.eval (u t)) 0)
    (e : ∀ v, p.m1 v=0) (f : ∀ v, p.m2 v v=0) : p.m3 x x x=0 := by
  have a := h.j3
  simp only [e,f,h.z0 (g.lower (by decide)),sub_zero,zero_div,add_zero] at a
  linarith [a.unique g]

variable (p)
def Seen (k : ℕ) (x : V) := ∃ u, p.Ray u x ∧ Jet k (fun t => p.eval (u t)) 0
theorem line_zero {f : ℝ → ℝ} (h : Continuous f) (g : ∀ᶠ t in small, f t=0) : f 0=0 :=
  tendsto_nhds_unique ((h.tendsto 0).mono_left (show small ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (tendsto_const_nhds.congr' (g.mono fun _ e => e.symm))
theorem regular {L : Form V} {n : V} {d : Finset I} {E : I → V}
    (hn : L n=1) (h : p.Eigen E d) (pos : 0<∑ i ∈ d, L (E i)^2)
    (t : ∀ v, L v=0 → p.Seen 3 v)
    (s : ∀ v, L v=0 → ∃ y, ∀ᶠ t : ℝ in small, (p.diff n).Seen 2 (v+t • y)) : p.zero3 := by
  obtain ⟨a,ha,ga⟩ := t 0 (map_zero L)
  obtain ⟨_,s0⟩ := s 0 (map_zero L)
  obtain ⟨_,b,hb,gb⟩ := s0.exists
  have Z := ha.z0 (ga.lower (by decide))
  have D : p.m1 n=0 := hb.z0 (gb.lower (by decide))
  have U (v : V) : p.m1 v=0 := by
    obtain ⟨w,hw,gw⟩ := t _ (tangent hn v)
    have G := p.lin (v-L v • n) n (L v)
    rw [sub_add_cancel,hw.z1 (gw.lower (by decide)),D] at G
    simpa using G
  have B (v : V) : (p.diff n).m1 v= -p.m2 v n := by
    simp only [m1,m2,diff,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have C (v : V) : (p.diff n).m2 v v=p.m3 v v n := by
    simp only [m2,m3,diff]
    exact Finset.sum_congr rfl fun i _ => by ring
  have W : ∀ v, p.m2 v v=0 := by
    apply p.kill2 hn h pos Z
    · intro v hv
      obtain ⟨w,hw,gw⟩ := t v hv
      exact hw.z2 (gw.lower (by decide)) U
    intro v hv
    obtain ⟨y,hy⟩ := s v hv
    have e : (fun t : ℝ => p.m2 (v+t • y) n) 0=0 := by
      apply line_zero (f:=fun t : ℝ => p.m2 (v+t • y) n)
      · simp only [m2,map_add,map_smul,smul_eq_mul];fun_prop
      filter_upwards [hy] with t ht
      obtain ⟨w,hw,gw⟩ := ht
      simpa [B] using hw.z1 (gw.lower (by decide))
    simpa using e
  refine ⟨Z,U,W,p.kill3 hn h pos U ?_ ?_⟩
  · intro v hv
    obtain ⟨w,hw,gw⟩ := t v hv
    exact hw.z3 gw U W
  have Y (v : V) : (p.diff n).m1 v=0 := by
    rw [B]
    have f := p.quad v n 1
    rw [W,W,W] at f
    linarith
  intro v hv
  obtain ⟨y,hy⟩ := s v hv
  have e : (fun t : ℝ => p.m3 (v+t • y) (v+t • y) n) 0=0 := by
    apply line_zero (f:=fun t : ℝ => p.m3 (v+t • y) (v+t • y) n)
    · simp only [m3,map_add,map_smul,smul_eq_mul];fun_prop
    filter_upwards [hy] with t ht
    obtain ⟨w,hw,gw⟩ := ht
    rw [←C]
    exact hw.z2 gw Y
  simpa using e
end Packet
end Sharp
end

-- Source module NormalFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Packet
variable (p : Packet V A)

theorem derivative (u n : V) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval (u+t • n)) ((p.diff n).eval (u+x • n)) x := by
  simp only [eval,diff,map_add,map_smul,smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro i hi
  have g : HasDerivAt (fun t => p.χ i u + t*p.χ i n) (p.χ i n) x := by
    simpa using (((hasDerivAt_id' x).mul_const (p.χ i n)).const_add (p.χ i u))
  convert (g.cos.const_mul (p.c i)).add (g.sin.const_mul (p.b i)) using 1
  ring

theorem segment (u n : V) (δ : ℝ) (e : δ ≠ 0) :
    ∃ r : ℝ, |r| ≤ |δ| ∧ (p.diff n).eval (u+r • n)=(p.eval (u+δ • n)-p.eval u)/δ := by
  let f (z : ℝ) := p.eval (u+z • n)
  let g (z : ℝ) := (p.diff n).eval (u+z • n)
  have D (z : ℝ) : HasDerivAt f (g z) z := p.derivative u n z
  have C : Continuous f := continuous_iff_continuousAt.mpr fun z => (D z).continuousAt
  rcases e.lt_or_gt with h|h
  · obtain ⟨r,⟨a,b⟩,v⟩ := exists_hasDerivAt_eq_slope f g h C.continuousOn (fun z _ => D z)
    refine ⟨r,by rw [abs_of_neg b,abs_of_neg h];linarith,?_⟩
    change g r=_
    rw [v]
    simp [f]
    ring
  obtain ⟨r,⟨a,b⟩,v⟩ := exists_hasDerivAt_eq_slope f g h C.continuousOn (fun z _ => D z)
  exact ⟨r,by rw [abs_of_pos a,abs_of_pos h];exact b.le,by simpa [f,g] using v⟩

def Pair (n x : V) := ∃ (u : ℝ → V) (δ : ℝ → ℝ) (k : ℕ) (c : ℝ), 1<k ∧ k≤3 ∧ c≠0 ∧
   Jet k δ c ∧ p.Ray u x ∧ Jet 5 (fun t => p.eval (u t)) 0 ∧
   Jet 5 (fun t => p.eval (u t+δ t • n)) 0

theorem pair_seen {n x : V} (h : p.Pair n x) : (p.diff n).Seen 2 x := by
  obtain ⟨u,δ,k,c,lo,hi,nz,d,P,Q,R⟩ := h
  have U (t : ℝ) : ∃ r : ℝ, |r| ≤ |δ t| ∧ (δ t ≠ 0 →
      (p.diff n).eval (u t+r • n)=(p.eval (u t+δ t • n)-p.eval (u t))/δ t) := by
    by_cases m : δ t=0
    · exact ⟨0,by simp [m],by simp [m]⟩
    obtain ⟨r,b,e⟩ := p.segment (u t) n _ m
    exact ⟨r,b,fun _ => e⟩
  choose r B D using U
  have J : Jet 1 r 0 := by
    have H := (d.lower lo).abs
    rw [abs_zero] at H
    exact H.bound (Eventually.of_forall B)
  refine ⟨fun t => u t+r t • n,?_,?_⟩
  · intro i hi'
    have g := (P i hi').add (J.scale (p.χ i n))
    simpa [diff,mul_comm] using g
  have M := R.sub Q
  rw [sub_zero] at M
  have W := M.down (k:=k+2) (by omega)
  unfold Jet at d W ⊢
  have G := W.div d nz
  rw [zero_div] at G
  apply G.congr'
  filter_upwards [d.eventually_ne nz,self_mem_nhdsWithin] with t ht (t0 : 0<t)
  have non : δ t ≠ 0 := by intro e; exact ht (by simp [e])
  rw [D t non,Pi.div_apply,pow_add]
  field_simp
end Packet
end Sharp
end

-- Source module AmbientFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Packet
variable (p : Packet V A)

/-- Integer labels can be obtained on a finite square by B·horizontal + vertical. -/
structure Triangles where
  i : A → ℤ
  j : A → ℤ
  E : ℤ → V
  ord : ∀ a ∈ p.s, 0 < i a ∧ i a < j a
  uniq : ∀ a ∈ p.s, ∀ b ∈ p.s, i a=i b → j a=j b → a=b
  coeff : ∀ a ∈ p.s, ∀ k, p.χ a (E k) =
    (if k=i a then 1 else 0)+(if k=j a then 1 else 0)-(if k=i a+j a then 1 else 0)
namespace Triangles
variable {p} (q : p.Triangles)
def top (a : A) := q.i a+q.j a

theorem hit {b : A} (hb : b ∈ p.s) (k : ℤ) (e : p.χ b (q.E k)≠0) :
    k=q.i b ∨ k=q.j b ∨ k=q.top b := by
  by_contra! h
  exact e (by simp [q.coeff b hb, h.1,h.2.1,show k≠q.i b+q.j b from h.2.2])
theorem isolate {a b : A} (ha : a ∈ p.s) (hb : b ∈ p.s)
    (ht : q.top b≤q.top a) (l : p.χ b (q.E (q.i a))≠0)
    (r : p.χ b (q.E (q.top a))≠0) : b=a := by
  have x := q.ord a ha
  have y := q.ord b hb
  have h := q.hit hb _ l
  have g := q.hit hb _ r
  unfold top at *
  apply q.uniq b hb a ha <;> omega
include q in
theorem recover (z : A → ℝ) (n : ℕ) (nz : n≠0)
    (h : ∀ v w, ∑ a ∈ p.s, z a*p.χ a v*(p.χ a w)^n=0) :
    ∀ a ∈ p.s, z a=0 := by
  intro b hb
  by_contra nb
  let s := p.s.filter fun a => z a≠0
  obtain ⟨a,ha,H⟩ := Finset.exists_max_image s q.top ⟨b,Finset.mem_filter.mpr ⟨hb,nb⟩⟩
  obtain ⟨m,u⟩ := Finset.mem_filter.mp ha
  have Z := h (q.E (q.i a)) (q.E (q.top a))
  rw [Finset.sum_eq_single_of_mem a m] at Z
  · have x := q.ord a m
    unfold top at Z
    simp [q.coeff a m,show q.i a≠q.j a by omega,show q.i a≠0 by omega,show q.j a≠0 by omega,u] at Z
  intro c mc ne
  by_cases e : z c=0
  · simp [e]
  by_cases l : p.χ c (q.E (q.i a))=0
  · simp [l]
  by_cases r : p.χ c (q.E (q.top a))=0
  · simp [r,zero_pow nz]
  exact (ne (q.isolate m mc (H _ (Finset.mem_filter.mpr ⟨mc,e⟩)) l r)).elim
include q in
theorem erase (z : p.zero3) : ∀ v, p.eval v=0 := by
  obtain ⟨_,_,u,w⟩ := z
  have C : ∀ a ∈ p.s, p.c a=0 := by
    apply q.recover p.c 1 (by decide)
    intro x y
    simp only [pow_one]
    change p.m2 x y=0
    have H := p.quad x y 1
    rw [u,u,u] at H
    linarith
  have B : ∀ a ∈ p.s, p.b a=0 := by
    apply q.recover p.b 2 (by decide)
    intro x y
    simp only [pow_two,←mul_assoc]
    change p.m3 x y y=0
    have H := p.cube x y 1
    have G := p.cube x y (-1)
    rw [w,w,w] at H G
    linarith
  intro v
  exact Finset.sum_eq_zero fun a ha => by simp [C a ha,B a ha]
end Triangles
end Packet
end Sharp
end

-- Source module ComponentFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Packet
variable (p : Packet V A)

def val (z : ℝ) (u : V) (w : A → ℝ → ℝ) (t : ℝ) :=
  ∑ a ∈ p.s, w a t*(p.c a*Real.cos (t*p.χ a u+z)+p.b a*Real.sin (t*p.χ a u+z))
def shifted (p : Packet V A) (w : A → ℝ → ℝ) (v : V) := fun a t => w a t*Real.sin (t*p.χ a v)
def Good (w : A → ℝ → ℝ) (z : ℝ) :=
  ∀ u, Jet 5 (fun t => p.val z u w t-p.val z 0 w t) 0

theorem step (w : A → ℝ → ℝ) (v : V) (z : ℝ) (g : p.Good w z) :
    ∀ u, Jet 5 (p.val (z+Real.pi/2) u (p.shifted w v)) 0 := by
  intro u
  have H := ((g (u+v)).sub (g (u-v))).scale (1/2)
  rw [sub_zero,mul_zero] at H
  apply H.congr
  apply Eventually.of_forall
  intro t
  rw [sub_sub_sub_cancel_right]
  simp only [val,shifted,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_add,map_sub,mul_add t (p.χ a u),mul_sub t (p.χ a u),show t*p.χ a u+t*p.χ a v+z=t*p.χ a u+z+t*p.χ a v by ring,
      show t*p.χ a u-t*p.χ a v+z=t*p.χ a u+z-t*p.χ a v by ring,←add_assoc (t*p.χ a u) z]
  simp only [Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

theorem nextStep (w : A → ℝ → ℝ) (v : V) (z : ℝ) (g : p.Good w z) :
    p.Good (p.shifted w v) (z+Real.pi/2) := by
  intro u
  simpa only [sub_zero] using (p.step w v z g u).sub (p.step w v z g 0)

def Separated := ∀ f : A → Prop, (∃ i ∈ p.s, f i) →
    ∃ a ∈ p.s, f a ∧ ∃ x y z r : V, p.χ a x*p.χ a y*p.χ a z*p.χ a r≠0 ∧
      ∀ b ∈ p.s, f b → b≠a → p.χ b x=0 ∨ p.χ b y=0 ∨ p.χ b z=0 ∨ p.χ b r=0

theorem simple (c : ℝ) : Jet 1 (fun t => t*c) c := by
  unfold Jet
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t (p : 0<t)
  rw [pow_one,mul_comm]
  field_simp

theorem component (D : p.Separated) (S : V) (unit : ∀ a ∈ p.s, p.χ a S=1)
    (g : ∀ v, Jet 5 (fun t : ℝ => p.eval (t • v)-p.eval 0) 0) :
    ∀ v, p.eval v=0 := by
  suffices Z : ∀ i ∈ p.s, p.c i=0 ∧ p.b i=0 by
    intro v
    exact Finset.sum_eq_zero fun a ha => by simp [(Z a ha).1,(Z a ha).2]
  by_contra! h
  obtain ⟨i,hi,e⟩ := h
  let f := fun a => ¬(p.c a=0 ∧ p.b a=0)
  obtain ⟨a,ha,non,x,y,z,r,ne,sep⟩ := D f ⟨i,hi,by exact fun b => e b.1 b.2⟩
  let w := fun (_ : A) (_ : ℝ) => (1:ℝ)
  have G : p.Good w 0 := by
    intro u
    simpa [eval,val,w,smul_eq_mul] using g u
  have H := p.step _ r _ (p.nextStep _ z _ (p.nextStep _ y _ (p.nextStep _ x _ G)))
  let W := fun t => Real.sin (t*p.χ a x)*Real.sin (t*p.χ a y)*Real.sin (t*p.χ a z)*Real.sin (t*p.χ a r)
  have A' (u : V) : Jet 5 (fun t => W t*(p.c a*Real.cos (t*p.χ a u)+p.b a*Real.sin (t*p.χ a u))) 0 := by
    apply (H u).congr
    apply Eventually.of_forall
    intro t
    unfold val
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [show (0:ℝ)+Real.pi/2+Real.pi/2+Real.pi/2+Real.pi/2=2*Real.pi by ring]
      simp [shifted,W,w]
    intro b hb no
    by_cases q : f b
    · rcases sep b hb q no with d|d|d|d <;> simp [shifted,d]
    simp only [f,not_not] at q
    simp [q.1,q.2]
  have J : Jet 4 W (p.χ a x*p.χ a y*p.χ a z*p.χ a r) :=
    ((((simple _).sin1).times (simple _).sin1).times (simple _).sin1).times (simple _).sin1
  have M := (A' 0).lower (k:=4) (by decide)
  have C : p.c a=0 := by
    apply (mul_eq_zero.mp (show p.c a*(p.χ a x*p.χ a y*p.χ a z*p.χ a r)=0 from
      (J.scale (p.c a)).unique (by simpa [mul_comm] using M))).resolve_right ne
  have L := (J.times (simple (p.χ a S)).sin1).scale (p.b a)
  have B : p.b a=0 := by
    have Q := L.unique (by
      apply (A' S).congr
      exact Eventually.of_forall fun t => by rw [C];ring)
    rw [unit a ha,mul_one] at Q
    exact (mul_eq_zero.mp Q).resolve_right ne
  exact non ⟨C,B⟩
end Packet
end Sharp
end

-- Source module SampleFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]

def Sample (K m : ℕ) (x : NS.Field) (f : ℝ → ℝ) :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ t in small, ∃ y : Shell K ∅ x,
    Sob m (C*t) (y.state-x) ∧ f t=rawT y.state-rawT x
def Projection (K m : ℕ) (x : NS.Field) (f : ℝ → ℝ) :=
  ∃ a b c, Sample K m x a ∧ Sample K m x b ∧ Sample K m x c ∧
    ∀ᶠ t in small, a t+b t-2*c t = 2*(Real.cos t-1)*f t

variable {f : ℝ → ℝ}
theorem Sample.flat (h : Sample K m x f) (g : Flat K m ∅ x) : Jet 5 f 0 := by
  obtain ⟨C,hC,H⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [H,g C hC (ε/2) (by positivity),self_mem_nhdsWithin] with t u b (ht : 0<t)
  obtain ⟨y,d,e⟩ := u
  rw [Real.dist_eq,sub_zero,e,abs_div,abs_of_pos (by positivity : 0<t^5)]
  exact ((div_le_iff₀ (by positivity)).mpr (b y d)).trans_lt (by linarith)

theorem Projection.flat (h : Projection K m x f) (g : Flat K m ∅ x) : Jet 3 f 0 := by
  obtain ⟨a,b,c,u,v,w,e⟩ := h
  have H := (((u.flat g).add (v.flat g)).sub ((w.flat g).scale 2)).congr e
  have j : Jet 1 (fun t => t) 1 := by simpa using Packet.simple 1
  have d := j.cos2.scale 2
  norm_num at H d
  unfold Jet at d H ⊢
  have G := H.div d (by norm_num)
  rw [zero_div] at G
  apply G.congr'
  filter_upwards [d.eventually_ne (by norm_num : (-1:ℝ)≠0),self_mem_nhdsWithin] with t nt (ht : 0<t)
  have D : Real.cos t-1≠0 := by intro e;exact nt (by simp [e])
  rw [Pi.div_apply]
  field_simp

namespace Packet
variable (p : Packet V A)
def Four (P : V → Prop) := ∀ v, ∃ y, P y ∧ P (y+(1:ℝ) • v) ∧ P (y+(2:ℝ) • v) ∧ P (y+(3:ℝ) • v)
theorem all_rays (R : Four (p.Seen 3)) : p.zero3 := by
  obtain ⟨_,⟨_,hu,gu⟩,_⟩ := R 0
  have U (v : V) : p.m1 v=0 := by
    obtain ⟨y,⟨_,a,b⟩,⟨_,c,d⟩,_⟩ := R v
    have H := p.lin y v 1
    rw [a.z1 (b.lower (by decide)),c.z1 (d.lower (by decide))] at H
    linarith
  have W (v : V) : p.m2 v v=0 := by
    obtain ⟨y,⟨_,a,b⟩,⟨_,c,d⟩,⟨_,e,f⟩,_⟩ := R v
    have H := p.quad y v 1
    have G := p.quad y v 2
    rw [a.z2 (b.lower (by decide)) U,c.z2 (d.lower (by decide)) U] at H
    rw [a.z2 (b.lower (by decide)) U,e.z2 (f.lower (by decide)) U] at G
    linarith
  refine ⟨hu.z0 (gu.lower (by decide)),U,W,?_⟩
  intro v
  obtain ⟨y,⟨_,a,b⟩,⟨_,c,d⟩,⟨_,e,f⟩,⟨_,g,h⟩⟩ := R v
  have H := p.cube y v 1
  have G := p.cube y v 2
  have J := p.cube y v 3
  rw [a.z3 b U W,c.z3 d U W] at H
  rw [a.z3 b U W,e.z3 f U W] at G
  rw [a.z3 b U W,g.z3 h U W] at J
  linarith

def TwoSamples (K m : ℕ) (x : NS.Field) (n v : V) :=
   ∃ (u : ℝ → V) (δ : ℝ → ℝ) (k : ℕ) (c : ℝ), 1<k ∧ k≤3 ∧ c≠0 ∧
    Jet k δ c ∧ p.Ray u v ∧ Sample K m x (fun t => p.eval (u t)) ∧
    Sample K m x (fun t => p.eval (u t+δ t • n))

def RegularData (K m : ℕ) (x : NS.Field) (E : I → V) (d : Finset I) (L : Form V) (n : V) :=
   L n=1 ∧ p.Eigen E d ∧ 0 < ∑ i ∈ d, L (E i)^2 ∧
   (∀ v, L v=0 → ∃ u, p.Ray u v ∧ Sample K m x (fun t => p.eval (u t))) ∧
   (∀ v, L v=0 → ∃ y, ∀ᶠ t : ℝ in small, p.TwoSamples K m x n (v+t • y))

theorem normal {n : V} {L : Form V} {E : I → V} {d : Finset I}
    (tr : p.Triangles) (h : p.RegularData K m x E d L n) (g : Flat K m ∅ x) :
    ∀ v, p.eval v=0 := by
  obtain ⟨l,e,s,r,w⟩ := h
  apply tr.erase
  apply p.regular l e s
  · intro v hv
    obtain ⟨u,a,b⟩ := r v hv
    exact ⟨u,a,(b.flat g).lower (by decide)⟩
  intro v hv
  obtain ⟨y,Y⟩ := w v hv
  refine ⟨y,?_⟩
  filter_upwards [Y] with t ht
  obtain ⟨u,δ,k,c,lo,hi,z,j,a,b,B⟩ := ht
  exact p.pair_seen ⟨u,δ,k,c,lo,hi,z,j,a,b.flat g,B.flat g⟩
end Packet
end Sharp
end

-- Source module RoutesFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]

def Visible (K m : ℕ) (x : NS.Field) :=
  ∃ (f : ℝ → ℝ) (k : ℕ) (a : ℝ), a≠0 ∧ Jet k f a ∧
    ((k≤5 ∧ Sample K m x f) ∨ (k≤3 ∧ ∃ q, Projection K m x q ∧ Sample K m x (fun t => f t+q t)))
def Projected (K m : ℕ) (x : NS.Field) (p : Packet V A) (v : V) :=
  ∃ u, p.Ray u v ∧ Projection K m x (fun t => p.eval (u t))
def Routes (K m : ℕ) (x : NS.Field) :=
  Visible K m x ∨
  ∃ (V A : Type) (_g : AddCommGroup V) (_m : Module ℝ V) (p : Packet V A),
  (∃ v, p.eval v≠0) ∧
    ((p.Separated ∧ (∃ S, ∀ a ∈ p.s, p.χ a S=1) ∧
        ∀ v, Sample K m x (fun t : ℝ => p.eval (t • v)-p.eval 0)) ∨
     (Nonempty p.Triangles ∧ (Packet.Four (Projected K m x p) ∨
        ∃ (I : Type) (E : I → V), ∃ d L n, p.RegularData K m x E d L n)))

theorem obstruct (h : Routes K m x) (g : Flat K m ∅ x) : False := by
  rcases h with ⟨f,k,a,e,j,⟨b,w⟩|⟨b,q,Q,U⟩⟩|⟨V,A,c,d,p,⟨v,nz⟩,r⟩
  · exact e (j.unique ((w.flat g).down b))
  · have F := ((U.flat g).down (b.trans (by decide : 3≤5))).sub ((Q.flat g).down b)
    exact e (j.unique (by simpa using F))
  rcases r with ⟨D,⟨S,u⟩,s⟩|⟨⟨tr⟩,t|⟨I,E,o,L,n,R⟩⟩
  · exact nz (p.component D S u (fun w => (s w).flat g) v)
  · have G (w : V) (u : Projected K m x p w) : p.Seen 3 w := by
      obtain ⟨u,h,s⟩ := u
      exact ⟨u,h,s.flat g⟩
    apply nz
    apply tr.erase
    apply p.all_rays
    intro w
    obtain ⟨y,a,b,c,d⟩ := t w
    exact ⟨y,G _ a,G _ b,G _ c,G _ d⟩
  exact nz (p.normal tr R g v)

/-- Exact remaining obligation for the universal statement. -/
def Coverage (K m : ℕ) {x : NS.Field} (hx : Initial K x) :=
    (∀ᶠ u in 𝓝 (base ∅ hx), rawT u.state=rawT x) ∨ Routes K m x

theorem upper_of_coverage (hv : 0<ν) (hm : 12≤m) (hx : Initial K x)
    (h : Coverage K m hx) {r : ℝ} (hr : ForecastRate K m ν ∅ x r) : r ≤ 5 := by
  apply reduce hv hm hx _ hr
  intro g
  exact h.resolve_right (fun v => obstruct v g)
end Sharp
end

-- Source module SeparableFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Edge
def Y (t : ℝ) := Real.cos t-1
theorem circle (x : ℝ) : Real.sin x ^2 + 2*Y x + Y x ^ 2=0 := by
  unfold Y
  nlinarith [Real.sin_sq_add_cos_sq x]
def D (a x y : ℝ) := Y y-a^2*Y x
def B (a h x y : ℝ) := 2+Y y+a^2*Y x-h*(Real.sin y+a*Real.sin x)
theorem two (a h b x y : ℝ)
    (e : Real.sin y-a*Real.sin x+h*D a x y+b=0) :
    B a h x y*D a x y=a^2*(1-a^2)*Y x^2+b*(Real.sin y+a*Real.sin x) := by
  unfold B D
  unfold D at e
  linear_combination circle y - a^2*circle x - (Real.sin y+a*Real.sin x)*e
theorem one (h b y : ℝ) (e : Real.sin y+h*Y y+b=0) :
    (2+(1+h^2)*Y y+2*h*b)*Y y= -b^2 := by
  linear_combination circle y - (Real.sin y-h*Y y-b)*e

variable {a h β : ℝ} {y b : ℝ → ℝ}
theorem baseJet : Jet 1 (fun t => t) 1 := by
  unfold Jet
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t (p : 0<t)
  simp [p.ne']
theorem jetY : Jet 2 Y (-1/2) := by unfold Y;simpa using baseJet.cos2
theorem jetB (h : ℝ) (j : Jet 1 y a) : Jet 0 (fun t => B a h t (y t)) 2 := by
  have two0 : Jet 0 (fun _ => 2) 2 := by simp [Jet]
  have z := ((two0.add (j.cos2.lower (k:=0) (by decide))).add
      ((jetY.lower (k:=0) (by decide)).scale (a^2))).sub
      (((j.sin1.lower (k:=0) (by decide)).add
        ((baseJet.sin1.lower (k:=0) (by decide)).scale a)).scale h)
  simpa [B,Y] using z

theorem cubic (j : Jet 1 y a) (k : Jet 2 b β)
    (e : ∀ᶠ t in small, Real.sin (y t)-a*Real.sin t+h*D a t (y t)+b t=0)
    (z : Jet 3 (fun t => D a t (y t)) 0) : β*(a+a)=0 := by
  have u := ((jetB h j).times z).congr (e.mono fun t q => two _ _ _ _ _ q)
  have f := ((jetY.times jetY).lower (k:=3) (by decide)).scale (a^2*(1-a^2))
  have g := k.times (j.sin1.add (baseJet.sin1.scale a))
  have r := u.unique (by simpa only [pow_two] using (show Jet 3
    (fun t => a^2*(1-a^2)*(Y t*Y t)+b t*(Real.sin (y t)+a*Real.sin t))
    (a^2*(1-a^2)*0+β*(a+a*1)) from f.add g))
  simpa using r

theorem quartic (j : Jet 1 y a)
    (e : ∀ᶠ t in small, Real.sin (y t)-a*Real.sin t+h*D a t (y t)+0=0)
    (z : Jet 4 (fun t => D a t (y t)) 0) : a^2*(1-a^2)=0 := by
  have u := ((jetB h j).times z).congr (e.mono fun t q => two _ _ _ _ _ q)
  simp only [zero_mul,add_zero,pow_two] at u
  have r := u.unique ((jetY.times jetY).scale (a*a*(1-a*a)))
  linarith

theorem singleton (j : Jet 1 y 0) (k : Jet 2 b β)
    (e : ∀ᶠ t in small, Real.sin (y t)+h*Y (y t)+b t=0)
    (z : Jet 4 (fun t => Y (y t)) 0) : β=0 := by
  have two0 : Jet 0 (fun _ => 2) 2 := by simp [Jet]
  have g := (two0.add ((j.cos2.lower (k:=0) (by decide)).scale (1+h^2))).add
    ((k.lower (k:=0) (by decide)).scale (2*h))
  have u := (g.times z).congr (e.mono fun t q => one _ _ _ q)
  simp only [pow_two] at u
  have r := u.unique (by simpa only [neg_one_mul] using (k.times k).scale (-1))
  nlinarith
end Edge
end Sharp
end

-- Source module ShiftFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Packet
variable (p : Packet V A)

variable {T x : V} {u : ℝ → V}
def UnitDir (T : V) := ∀ a ∈ p.s, p.χ a T=1
theorem turn (U : p.UnitDir T) (v : V) (t : ℝ) :
    p.eval (v+t • T)=Real.cos t*p.eval v+Real.sin t*(p.diff T).eval v := by
  simp only [eval,diff,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha => by
    rw [map_add,map_smul,smul_eq_mul,U a ha,mul_one,Real.cos_add,Real.sin_add]
    ring
theorem central (U : p.UnitDir T) (v : V) (t : ℝ) :
    p.eval (v+t • T)+p.eval (v+(-t) • T)-2*p.eval v=2*(Real.cos t-1)*p.eval v := by
  rw [p.turn U,p.turn U,Real.cos_neg,Real.sin_neg]
  ring

theorem shift2 (U : p.UnitDir T) (r : p.Ray u x) (tangent : p.m1 T=0)
    (e : ∀ᶠ t in small, p.eval (u t)=p.m0) :
    Jet 2 (fun t => p.eval (u t+t • T)-p.m0) (-p.m0/2+(p.diff T).m1 x) := by
  have H := (show (p.diff T).Ray u x from r).j1
  have Z : (p.diff T).m0=0 := tangent
  simp only [Z,sub_zero] at H
  have A := (Edge.jetY.scale p.m0).add (Edge.baseJet.sin1.times H)
  rw [show p.m0*(-1/2)+1*(p.diff T).m1 x= -p.m0/2+(p.diff T).m1 x by ring] at A
  apply A.congr
  filter_upwards [e] with t ht
  rw [p.turn U,ht,Edge.Y];ring

def realPart : Packet V A := ⟨p.s,p.χ,p.b,fun _ => 0⟩
theorem shift3 (U : p.UnitDir T) (r : p.Ray u x) (tangent : p.m1 T=0)
    (κ : ℝ) (prop : ∀ a ∈ p.s, p.c a=κ*p.b a) (e : ∀ᶠ t in small, p.eval (u t)=p.m0) :
    Jet 3 (fun t => p.eval (u t+t • T)-p.m0)
      ((1+κ^2)*(-p.realPart.m2 x x/2)) := by
  have Z : p.realPart.m0=0 := by
    unfold m1 at tangent
    simpa [realPart,m0,Finset.sum_congr rfl (fun a ha => show p.b a*p.χ a T=p.b a by rw [U a ha,mul_one])] using tangent
  have M : p.m0=0 := by
    change ∑ a ∈ p.s, p.b a=0 at Z
    unfold m0
    rw [Finset.sum_congr rfl prop,← Finset.mul_sum,Z,mul_zero]
  have J := (show p.realPart.Ray u x from r).j2
  have F (v : V) : p.realPart.m1 v=0 := by simp [realPart,m1]
  simp only [Z,F,sub_zero] at J
  have A := Edge.baseJet.sin1.times (J.scale (1+κ^2))
  rw [one_mul] at A
  have B (v : V) : (p.diff T).eval v+κ*p.eval v=(1+κ^2)*p.realPart.eval v := by
    simp only [eval,realPart,diff,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by rw [U a ha,prop a ha];ring
  apply A.congr
  filter_upwards [e] with t ht
  rw [p.turn U,←B,ht,M]
  ring

theorem correction {a b d : ℝ → ℝ} {k : ℕ} {c : ℝ}
    (j : Jet k a c) (h : Tendsto b small (𝓝 1)) (e : ∀ᶠ t in small, a t+d t*b t=0) :
    Jet k d (-c) := by
  unfold Jet at *
  have G := j.neg.div h one_ne_zero
  rw [div_one] at G
  apply G.congr'
  filter_upwards [e,h.eventually_ne one_ne_zero] with t ht hn
  rw [Pi.div_apply,show a t= -(d t*b t) by linarith]
  field_simp
end Packet
end Sharp
end

-- Source module RepairFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Packet
variable (p : Packet V A)

variable {n x : V} {u : ℝ → V} {k : ℕ} {a : ℝ}
theorem increment (hn : p.m1 n=1) (r : p.Ray u x)
    {δ : ℝ → ℝ} (hd : Tendsto δ small (𝓝 0)) :
    ∃ b : ℝ → ℝ, Tendsto b small (𝓝 1) ∧
      ∀ t, p.eval (u t+δ t • n)=p.eval (u t)+δ t*b t := by
  have H (t : ℝ) : ∃ w : ℝ, |w|≤|δ t| ∧
      p.eval (u t+δ t • n)=p.eval (u t)+δ t*(p.diff n).eval (u t+w • n) := by
    by_cases h : δ t=0
    · exact ⟨0,by simp [h],by simp [h]⟩
    obtain ⟨w,W,e⟩ := p.segment (u t) n _ h
    exact ⟨w,W,by rw [e,mul_div_cancel₀ _ h];ring⟩
  choose w W E using H
  have L : Tendsto w small (𝓝 0) := by
    have d : Jet 0 (fun t => |δ t|) 0 := by simpa [Jet] using hd.abs
    simpa [Jet] using d.bound (a:=w) (Eventually.of_forall W)
  refine ⟨_,?_,E⟩
  have Z : 1=∑ i ∈ p.s, p.b i*p.χ i n := hn.symm
  rw [Z]
  simp only [eval,diff]
  apply tendsto_finsetSum
  intro i hi
  have Y : Tendsto (fun t => p.χ i (u t+w t • n)) small (𝓝 0) := by
    have U : Tendsto (fun t => p.χ i (u t)) small (𝓝 0) := by
      simpa [Jet] using (r i hi).lower (k:=0) (by decide)
    simpa [smul_eq_mul] using U.add (L.mul_const (p.χ i n))
  simpa [Function.comp_def] using ((((Real.continuous_cos.tendsto 0).comp Y)).const_mul (p.b i*p.χ i n)).add ((((Real.continuous_sin.tendsto 0).comp Y)).const_mul (-p.c i*p.χ i n))

theorem endpoint (hn : p.m1 n=1) (r : p.Ray u x) (hk : 0<k)
    (j : Jet k (fun t => p.eval (u t)-p.m0) a) (c : ℝ) :
    Jet k (fun t => p.eval (u t+(c*t^k) • n)-p.m0) (a+c) := by
  have Z : Tendsto (fun t : ℝ => c*t^k) small (𝓝 0) := by
    simpa [zero_pow hk.ne'] using (smallId.pow k).const_mul c
  obtain ⟨b,B,E⟩ := p.increment hn r Z
  unfold Jet at j ⊢
  have H := j.add (B.const_mul c)
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  rw [E]
  field_simp
  ring

theorem repairPath (hn : p.m1 n=1) (r : p.Ray u x) (hk : 0<k)
    (j : Jet k (fun t => p.eval (u t)-p.m0) a) :
    ∃ δ : ℝ → ℝ, Jet k δ (-a) ∧ ∀ᶠ t in small, p.eval (u t+δ t • n)=p.m0 := by
  let c := |a|+1
  have cp : 0<c := by unfold c;positivity
  have L := p.endpoint hn r hk j (-c)
  have R := p.endpoint hn r hk j c
  unfold Jet at L R
  have F : ∀ᶠ t in small, ∃ d ∈ Icc (-c*t^k) (c*t^k), p.eval (u t+d • n)=p.m0 := by
    filter_upwards [self_mem_nhdsWithin,L.eventually (gt_mem_nhds
        (show a+ -c<0 by unfold c;linarith [le_abs_self a])),
      R.eventually (lt_mem_nhds (show 0<a+c by unfold c;linarith [neg_le_abs a]))]
      with t (ht : 0<t) l h
    have J : Continuous (fun d : ℝ => p.eval (u t+d • n)) :=
      continuous_iff_continuousAt.mpr fun d => (p.derivative _ _ d).continuousAt
    apply intermediate_value_Icc (mul_le_mul_of_nonneg_right (by linarith : -c≤c)
      (by positivity : 0≤t^k)) J.continuousOn
    have w : 0<t^k := by positivity
    exact ⟨(sub_neg.mp (show p.eval (u t+(-c*t^k) • n)-p.m0<0 by simpa using (div_lt_iff₀ w).mp l)).le,
      (sub_pos.mp ((div_pos_iff_of_pos_right w).mp h)).le⟩
  let P (t d : ℝ) := d ∈ Icc (-c*t^k) (c*t^k) ∧ p.eval (u t+d • n)=p.m0
  have U (t : ℝ) : ∃ d, (∃ z, P t z) → P t d := by
    by_cases e : ∃ z, P t z
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose δ D using U
  have E : ∀ᶠ t in small, P t (δ t) := F.mono D
  have M : Tendsto δ small (𝓝 0) := by
    have z (b : ℝ) : Tendsto (fun t : ℝ => b*t^k) small (𝓝 0) := by
      simpa [zero_pow hk.ne'] using (smallId.pow k).const_mul b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (z (-c)) (z c)
      (E.mono fun _ h => h.1.1) (E.mono fun _ h => h.1.2)
  obtain ⟨b,B,G⟩ := p.increment hn r M
  refine ⟨δ,correction j B ?_,E.mono fun _ h => h.2⟩
  filter_upwards [E] with t e
  linarith [e.2,G t]
end Packet
end Sharp
end

-- Source module ContactFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Packet
variable (p : Packet V A)

variable {B : Type} (q : Packet V B)
def Speed (u : ℝ → V) (v : V) := ∀ l : Form V, Jet 1 (fun t => l (u t)) (l v)
def Carries (K m : ℕ) (x : NS.Field) := ∀ u v, Speed u v →
  (∀ᶠ t in small, q.eval (u t)=q.m0) → Sample K m x (fun t => p.eval (u t))
def Contact (T v : V) := ∀ u, Speed u v → (∀ᶠ t in small, q.eval (u t)=q.m0) →
  ∃ k c, 1<k ∧ k≤3 ∧ c≠0 ∧ Jet k (fun t : ℝ => q.eval (u t+t • T)-q.m0) c

variable {n T v : V} {u : ℝ → V} {L : Form V}
theorem speed_ray (h : Speed u v) : p.Ray u v := fun _ _ => h _
theorem speed_add (h : Speed u v) {a : ℝ → ℝ} (e : Jet 1 a 0) (n : V) :
    Speed (fun t => u t+a t • n) v := by
  intro l
  simpa [smul_eq_mul,mul_comm] using (h l).add (e.scale (l n))
theorem path (hn : p.m1 n=1) (hv : p.m1 v=0) :
    ∃ u, Speed u v ∧ ∀ᶠ t in small, p.eval (u t)=p.m0 := by
  have U : Speed (fun t : ℝ => t • v) v := by
    intro l
    simpa [smul_eq_mul] using simple (l v)
  obtain ⟨δ,j,f⟩ := p.repairPath hn (p.speed_ray U) (by decide : 0<1) (p.speed_ray U).j1
  rw [hv,neg_zero] at j
  exact ⟨_,speed_add U j n,f⟩

theorem data (hn : L n=1) (G : ∀ z, q.m1 z=L z) (U : ∀ i ∈ p.s, p.χ i T=0)
    (samples : p.Carries q K m x)
    (generic : ∀ v, L v=0 → ∃ y, ∀ᶠ t : ℝ in small, L (v+t • y)=0 ∧ q.Contact T (v+t • y))
    {d : Finset I} {E : I → V} (h : p.Eigen E d) (pos : 0<∑ i ∈ d, L (E i)^2) :
    p.RegularData K m x E d L n := by
  have M := (G n).trans hn
  refine ⟨hn,h,pos,?_,?_⟩
  · intro v hv
    obtain ⟨u,A,D⟩ := q.path M ((G v).trans hv)
    exact ⟨u,p.speed_ray A,samples u v A D⟩
  intro v hv
  obtain ⟨y,Y⟩ := generic v hv
  refine ⟨y,?_⟩
  filter_upwards [Y] with s hs
  obtain ⟨u,A,D⟩ := q.path M ((G _).trans hs.1)
  obtain ⟨k,c,lo,hi,z,J⟩ := hs.2 u A D
  have W : Speed (fun t : ℝ => u t+t • T) (v+s • y+T) := by
    intro l
    simpa [smul_eq_mul] using (A l).add (simple (l T))
  obtain ⟨δ,j,e⟩ := q.repairPath M (q.speed_ray W) (by omega : 0<k) J
  refine ⟨u,δ,k,-c,lo,hi,neg_ne_zero.mpr z,j,p.speed_ray A,samples u _ A D,?_⟩
  have R := samples _ _ (speed_add W (j.lower lo) n) e
  have B : (fun t => p.eval (u t+t • T+δ t • n))=(fun t => p.eval (u t+δ t • n)) := by
    funext t
    unfold eval
    exact Finset.sum_congr rfl fun i hi' => by simp [U i hi']
  rwa [B] at R

theorem linear_contact (U : p.UnitDir T) (tangent : p.m1 T=0)
    (z : -p.m0/2+(p.diff T).m1 v≠0) : p.Contact T v := by
  intro u r e
  exact ⟨2,_,by decide,by decide,z,p.shift2 U (p.speed_ray r) tangent e⟩
theorem quadratic_contact (U : p.UnitDir T) (tangent : p.m1 T=0)
    (κ : ℝ) (prop : ∀ a ∈ p.s, p.c a=κ*p.b a) (z : p.realPart.m2 v v≠0) :
    p.Contact T v := by
  intro u r e
  exact ⟨3,_,by decide,by decide,mul_ne_zero (show 1+κ^2≠0 by positivity)
    (div_ne_zero (neg_ne_zero.mpr z) (by norm_num)),p.shift3 U (p.speed_ray r) tangent κ prop e⟩

theorem constrained_upper (hv : 0<ν) (hm : 12≤m) (hx : Initial K x)
    (tr : p.Triangles) (non : ∃ v, p.eval v≠0)
    (hn : L n=1) (G : ∀ z, q.m1 z=L z) (U : ∀ i ∈ p.s, p.χ i T=0)
    (samples : p.Carries q K m x)
    (generic : ∀ v, L v=0 → ∃ y, ∀ᶠ t : ℝ in small, L (v+t • y)=0 ∧ q.Contact T (v+t • y))
    {d : Finset I} {E : I → V} (h : p.Eigen E d) (pos : 0<∑ i ∈ d, L (E i)^2)
    {r : ℝ} (hr : ForecastRate K m ν ∅ x r) : r≤5 := by
  obtain ⟨w,W⟩ := non
  exact upper_of_coverage hv hm hx (.inr (.inr ⟨V,A,_,_,p,⟨w,W⟩,.inr
    ⟨⟨tr⟩,.inr ⟨I,E,d,L,n,p.data q hn G U samples generic h pos⟩⟩⟩)) hr
end Packet
end Sharp
end

-- Source module FiveOrders
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]

theorem first (hv : 0<ν) (hm : 12≤m) :
    ForecastRate 4 m ν ∅ (pairField 1 1 0 1 0) 1 := by
  have H := XR.quotient (a:=1) (b:=1) (y:=0) (F:=1) (c:=1) (n:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t => 1036800*t^3-1969920*t^2+853056*t+80640) (by fun_prop) (by intro t;ring)
  norm_num [XR.other] at H
  simpa using realizeRate hv hm (K:=4) (a:=1) (b:=1) (y:=0) (F:=1) (by decide) (by norm_num) (by norm_num) (n:=1)
    (by decide) (c:= -(96/5)) (by norm_num) (by simpa using H)

theorem second (hv : 0<ν) (hm : 12≤m) :
    ForecastRate 4 m ν ∅ (pairField 1 1 0 0 0) 2 := by
  have H := XR.quotient (a:=1) (b:=1) (y:=0) (F:=0) (c:=1) (n:=2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t => 186624*t^2-20160) (by fun_prop) (by intro t;ring)
  norm_num [XR.other] at H
  simpa using realizeRate hv hm (K:=4) (by decide) (by norm_num) (by norm_num) (n:=2)
    (by decide) (by norm_num) H

theorem allFive (hv : 0<ν) (hm : 12≤m) (r : ℝ)
    (h : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5) :
    ∃ x, Initial 4 x ∧ ForecastRate 4 m ν ∅ x r := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,initPair (by decide) _ _ _ _ _,first hv hm⟩
  · exact ⟨_,initPair (by decide) _ _ _ _ _,second hv hm⟩
  · exact ⟨_,initPair (by decide) _ _ _ _ _,cubicPDE hv hm (by decide)⟩
  · exact ⟨_,initPair (by decide) _ _ _ _ _,quarticPDE hv hm (by decide)⟩
  exact ⟨_,Quint.initial 1,Quint.quintic hv hm⟩

theorem sharp_if_covered (hv : 0<ν) (hm : 12≤m)
    (cov : ∀ (K : ℕ) (x : NS.Field) (hx : Initial K x), Coverage K m hx) :
    IsGreatest {r | ∃ K x, Initial K x ∧ ForecastRate K m ν ∅ x r} 5 := by
  refine ⟨⟨4,_,Quint.initial 1,Quint.quintic hv hm⟩,?_⟩
  rintro r ⟨K,x,hx,hr⟩
  exact upper_of_coverage hv hm hx (cov _ _ hx) hr

end Sharp
end

-- Source module LabelsFive
noncomputable section
namespace Sharp
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {V A I : Type} [AddCommGroup V] [Module ℝ V]
namespace Packet
variable (p : Packet V A)

/-- Remaining characters in component coordinates, with identical labels combined. -/
structure Labels where
  i : A → ℤ
  j : A → ℤ
  k : A → ℤ
  E : ℤ → V
  S : V
  unit : ∀ a ∈ p.s, p.χ a S=1
  order : ∀ a ∈ p.s, i a≤j a
  normal : ∀ a ∈ p.s, (i a=k a ∨ j a=k a) → i a=k a ∧ j a=k a
  uniq : ∀ a ∈ p.s, ∀ b ∈ p.s, i a=i b → j a=j b → k a=k b → a=b
  coeff : ∀ a ∈ p.s, ∀ l, p.χ a (E l) =
    (if l=i a then 1 else 0)+(if l=j a then 1 else 0)-(if l=k a then 1 else 0)

namespace Labels
variable {p} (q : p.Labels)
theorem hit {b : A} (hb : b ∈ p.s) (l : ℤ) (e : p.χ b (q.E l)≠0) :
    l=q.i b ∨ l=q.j b ∨ l=q.k b := by
  by_contra! h
  exact e (by simp [q.coeff b hb, h.1,h.2.1,h.2.2])
theorem minus {b : A} (hb : b ∈ p.s) (l : ℤ) (e : p.χ b (q.E l)≠0)
    (u : p.χ b (q.E l-q.S)≠0) :
    l=q.k b ∨ q.i b=q.j b := by
  by_contra! h
  rw [map_sub,q.unit b hb,q.coeff b hb] at u
  rcases q.hit hb l e with rfl|rfl|rfl
  · exact u (by simp [h.1,h.2])
  · exact u (by simp [h.1,h.2.symm])
  exact h.1 rfl
theorem double {b : A} (hb : b ∈ p.s) (l : ℤ) (e : p.χ b (q.E l)≠0)
    (u : p.χ b (q.E l-q.S)≠0) (v : p.χ b (q.E l+q.S)≠0) :
    l=q.i b ∧ l=q.j b := by
  rw [map_sub,q.unit b hb,q.coeff b hb] at u
  rw [map_add,q.unit b hb,q.coeff b hb] at v
  rw [q.coeff b hb] at e
  have H := q.normal b hb
  split_ifs at e u v <;> (norm_num at e) <;> (norm_num at u) <;> (norm_num at v); omega
include q in
theorem separated : p.Separated := by
  intro f h
  by_cases M : ∃ a ∈ p.s, f a ∧ q.i a≠q.j a
  · obtain ⟨a,m,F,n⟩ := M
    have H := q.normal a m
    have ij := q.order a m
    have ik : q.i a≠q.k a := by omega
    have jk : q.j a≠q.k a := by omega
    refine ⟨a,m,F,q.E (q.i a),q.E (q.j a),q.E (q.k a),q.E (q.k a)-q.S,?_,?_⟩
    · norm_num [map_sub,q.unit a m,q.coeff a m,n,n.symm,ik,jk,ik.symm,jk.symm]
    intro b mb _ ne
    by_contra! e
    have r := q.hit mb _ e.1
    have s := q.hit mb _ e.2.1
    have t := q.hit mb _ e.2.2.1
    have u := q.minus mb _ e.2.2.1 e.2.2.2
    have o := q.order b mb
    exact ne (q.uniq b mb a m (by omega) (by omega) (by omega))
  push Not at M
  by_cases W : ∃ a ∈ p.s, f a ∧ q.i a≠q.k a
  · obtain ⟨a,m,F,n⟩ := W
    have ij := M a m F
    have jk : q.j a≠q.k a := by omega
    refine ⟨a,m,F,q.E (q.i a),q.E (q.i a)-q.S,q.E (q.i a)+q.S,q.E (q.k a),?_,?_⟩
    · norm_num [map_sub,map_add,q.unit a m,q.coeff a m,ij,jk,jk.symm]
    intro b mb _ ne
    by_contra! e
    have r := q.double mb _ e.1 e.2.1 e.2.2.1
    have s := q.hit mb _ e.2.2.2
    exact ne (q.uniq b mb a m (by omega) (by omega) (by omega))
  push Not at W
  obtain ⟨a,m,F⟩ := h
  have ij := M a m F
  have ik := W a m F
  refine ⟨a,m,F,q.E (q.i a),q.S,q.S,q.S,?_,?_⟩
  · norm_num [q.unit a m,q.coeff a m,ij,show q.j a=q.k a by omega]
  intro b mb fb ne
  by_contra! e
  have r := q.hit mb _ e.1
  have s := M b mb fb
  have t := W b mb fb
  exact ne (q.uniq b mb a m (by omega) (by omega) (by omega))
include q in
theorem component_upper (hv : 0<ν) (hm : 12≤m) (hx : Initial K x)
    (non : ∃ v, p.eval v≠0)
    (lift : ∀ v, Sample K m x (fun t : ℝ => p.eval (t • v)-p.eval 0))
    {r : ℝ} (hr : ForecastRate K m ν ∅ x r) : r≤5 := by
  exact upper_of_coverage hv hm hx (.inr (.inr ⟨V,A,_,_,p,non,.inl
    ⟨q.separated,⟨q.S,q.unit⟩,lift⟩⟩)) hr
end Labels
end Packet
end Sharp
end
