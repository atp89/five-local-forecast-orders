module

public import FiveRates

@[expose] public section

-- Source module Synthesis
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
abbrev Signal := ℂ → ℂ → ℝ
abbrev Tone := Bool × ℕ
def value (e : Tone) (z w : ℂ) := (if e.1 then z else w)^e.2
def waveSum (C : Finset ℤ) (e : ℤ → Tone) (A : ℤ → ℂ) (l : ℤ → ℝ) (z w : ℂ) :=
  ∑ i ∈ C, l i * (A i * value (e i) z w).re
def edge (i : ℤ) : Wave := (i,4)
def rateH (i : ℤ) := injEdge (edge i)
def rateR (i : ℤ) := fluxEdge (edge i)
def factor (i : ℤ) := (i:ℝ)^2*((i:ℝ)^2-16)/8
def allowed (i : ℤ) := 5 ≤ i ∧ i%2=1
theorem validE {i : ℤ} (h : allowed i) : Anchor.valid (edge i) := ⟨by unfold allowed at h;change 0 < i;omega,by norm_num [edge]⟩
theorem rateEq (i : ℤ) : rateR i = rateH i * factor i := by
  unfold rateR rateH fluxEdge factor
  simp [energy,edge,below];ring
theorem sepE {i j : ℤ} (a : allowed i) (h : i<j) : factor i<factor j := by
  have x : (5:ℝ) ≤ i := by exact_mod_cast a.1
  have y : (i:ℝ)<j := by exact_mod_cast h
  have r : (i:ℝ)^2 < (j:ℝ)^2 := by nlinarith
  unfold factor
  nlinarith [mul_pos (sub_pos.mpr r) (show (0:ℝ) < (j:ℝ)^2 + (i:ℝ)^2 -16 by nlinarith)]
def sound (C : Finset ℤ) (e : ℤ → Tone) (A : ℤ → ℂ) :=
  ∀ i ∈ C, allowed i ∧ 0 < (e i).2 ∧ A i ≠ 0
def represents (H R : Signal) :=
  ∃ (C : Finset ℤ) (e : ℤ → Tone) (A : ℤ → ℂ), sound C e A ∧
    ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
    waveSum C e A rateH z w - waveSum C e A rateH 1 1 = H z w - H 1 1 ∧
    waveSum C e A rateR z w - waveSum C e A rateR 1 1 = R z w - R 1 1
theorem fresh (C : Finset ℤ) : ∃ i j : ℤ, allowed i ∧ allowed j ∧ i<j ∧ i ∉ C ∧ j ∉ C := by
  obtain ⟨m,h⟩ := C.finite_toSet.bddAbove
  have := abs_nonneg m
  have := le_abs_self m
  refine ⟨2*|m|+5,2*|m|+7,by unfold allowed;omega,by unfold allowed;omega,by omega,?_,?_⟩
  all_goals intro a;have := h a;omega
theorem mix {i j : ℤ} (a : allowed i) (b : allowed j) (d : i<j) (U V : ℂ) :
    ∃ B D : ℂ, (rateH i:ℂ)*B+rateH j*D=U ∧ (rateR i:ℂ)*B+rateR j*D=V := by
  have x : (rateH i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (edgeWeights (validE a)).1
  have y : (rateH j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (edgeWeights (validE b)).1
  have z : (factor j:ℂ)-factor i ≠ 0 :=
    sub_ne_zero.mpr (fun e => (sepE a d).ne (Complex.ofReal_injective e.symm))
  let t := (V-(factor i:ℂ)*U)/((factor j:ℂ)-factor i)
  refine ⟨(U-t)/(rateH i:ℂ),t/(rateH j:ℂ),?_,?_⟩
  · rw [mul_div_cancel₀ _ x,mul_div_cancel₀ _ y,sub_add_cancel]
  rw [rateEq,rateEq,Complex.ofReal_mul,Complex.ofReal_mul]
  have e : ((factor j:ℂ)-factor i)*t=V-(factor i:ℂ)*U := mul_div_cancel₀ _ z
  field_simp
  linear_combination e
theorem addOne {C : Finset ℤ} {e : ℤ → Tone} {A : ℤ → ℂ} (s : sound C e A)
    {i : ℤ} (a : allowed i) (f : i ∉ C) (k : Tone) (p : 0<k.2) (B : ℂ) :
    ∃ C' e' A', sound C' e' A' ∧ (∀ j, j ≠ i → j ∉ C → j ∉ C') ∧
    ∀ l z w, waveSum C' e' A' l z w = waveSum C e A l z w + l i*(B*value k z w).re := by
  by_cases b : B=0
  · exact ⟨C,e,A,s,fun _ _ h => h,by simp [b]⟩
  refine ⟨insert i C,Function.update e i k,Function.update A i B,?_,?_,?_⟩
  · intro j h
    rcases Finset.mem_insert.mp h with rfl|u
    · simpa using And.intro a (And.intro p b)
    have jn : j≠i := by rintro rfl;exact f u
    simpa [jn] using s j u
  · simp;grind
  intro l z w
  rw [waveSum,Finset.sum_insert f,Function.update_self,Function.update_self,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have jn : j≠i := by rintro rfl;exact f hj
  simp [jn]
end XU
end

-- Source module Harmonic
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {H R : Signal}
theorem superpose (h : represents H R) (k : Tone) (U V : ℂ) :
    represents (fun z w => H z w + (U * value k z w).re)
      (fun z w => R z w + (V * value k z w).re) := by
  obtain ⟨C,e,A,s,h⟩ := h
  by_cases zero : k.2=0
  · refine ⟨C,e,A,s,fun z w p q => ?_⟩
    simpa [value,zero] using h z w p q
  obtain ⟨i,j,a,b,d,r,t⟩ := fresh C
  obtain ⟨B,D,u,v⟩ := mix a b d U V
  obtain ⟨C',e',A',s',f,g⟩ := addOne s a r k (by omega) B
  obtain ⟨T,F,G,S,_,g'⟩ := addOne s' b (f _ d.ne' t) k (by omega) D
  have E (l : ℤ → ℝ) (P : ℂ) (eq : (l i:ℂ)*B+l j*D=P) (z w : ℂ) :
      waveSum T F G l z w = waveSum C e A l z w + (P * value k z w).re := by
    rw [g',g,←eq,add_mul,mul_assoc (l i:ℂ),mul_assoc (l j:ℂ),Complex.add_re,
        add_assoc]
    simp [Complex.mul_re]
  refine ⟨T,F,G,S,fun z w p q => ?_⟩
  rw [E _ _ u,E _ _ u,E _ _ v,E _ _ v]
  obtain ⟨x,y⟩ := h z w p q
  constructor <;> linarith
theorem updateH (h : represents H R) (t : Bool) (k : ℕ) (U : ℂ) :
    represents (fun z w => H z w + (U*(if t then z else w)^k).re) R := by
  simpa [value] using superpose h (t,k) U 0
theorem mulStep (x z : ℂ) (k : ℕ) (p : ‖z‖=1) :
    (x*z^k).re*z.im =
    ((-Complex.I*x/2)*z^(k+1)).re +
      ((if k=0 then conj (Complex.I*x/2) else Complex.I*x/2)*z^(if k=0 then 1 else k-1)).re := by
  have g : ((if k=0 then conj (Complex.I*x/2) else Complex.I*x/2)*z^(if k=0 then 1 else k-1)).re =
      ((Complex.I*x/2)*z^k*conj z).re := by
    cases k with
    | zero =>
      simp only [ite_true,pow_one,pow_zero,mul_one,← Complex.conj_re ((Complex.I*x/2)*conj z)]
      rw [map_mul,starRingEnd_self_apply]
    | succ k =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,pow_succ]
      rw [mul_assoc,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,p];simp
  rw [g,pow_succ]
  generalize z^k=y
  simp [Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im];ring
theorem powerH (h : represents H R) (t : Bool) (n k : ℕ) (U : ℂ) :
    represents (fun z w => H z w + (U*(if t then z else w)^k).re *
      (if t then z else w).im^n) R := by
  induction n generalizing H k U with
  | zero => simpa using updateH h t k U
  | succ n ih =>
    obtain ⟨C,e,A,s,l⟩ := ih (ih h (k+1) (-Complex.I*U/2)) (if k=0 then 1 else k-1)
      (if k=0 then conj (Complex.I*U/2) else Complex.I*U/2)
    refine ⟨C,e,A,s,fun z w p q => ?_⟩
    have eq (z w : ℂ) (p : ‖z‖=1) (q : ‖w‖=1) :
        (U*(if t then z else w)^k).re * (if t then z else w).im^(n+1) =
        ((-Complex.I*U/2)*(if t then z else w)^(k+1)).re*(if t then z else w).im^n +
        ((if k=0 then conj (Complex.I*U/2) else Complex.I*U/2)*(if t then z else w)^(if k=0 then 1 else k-1)).re *
          (if t then z else w).im^n := by
      rw [←add_mul,←mulStep _ _ _ (by split <;> assumption),pow_succ];ring
    dsimp only
    rw [eq z w p q,eq 1 1 norm_one norm_one,←add_assoc,←add_assoc (H 1 1)]
    exact l z w p q
theorem target (p q : ℕ) : represents (fun z w => z.im^p-w.im^q) (fun _ w => w.im) := by
  have h : represents (fun _ _ => 0) (fun _ _ => 0) :=
    ⟨∅,fun _ => (true,0),fun _ => 0,by simp [sound],by simp [waveSum]⟩
  have g := superpose (powerH (powerH h true p 0 1) false q 0 (-1)) (false,1) (-0) (-Complex.I)
  simpa [value,sub_eq_add_neg] using g
end XU
end

-- Source module Board
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
def level (n : ℕ) (e : Tone) : ℕ := 16 * (if e.1 then 1 else n+1) * e.2
def label (n j : ℕ) : Tone :=
  if j%16=0 then (if j/16 ≤ n then (true,j/16) else (false,j/16/(n+1))) else (true,0)
theorem lowLevel {n : ℕ} {e : Tone} (p : 0<e.2) : 16 ≤ level n e := by
  unfold level;split <;> nlinarith
theorem levelLabel {n : ℕ} {e : Tone} (p : 0<e.2) (l : e.2≤n) :
    label n (level n e)=e := by
  obtain ⟨t,j⟩ := e
  change 0<j at p
  change j≤n at l
  cases t
  · have a : n < (n+1)*j := by nlinarith
    simp [label,level,mul_assoc,not_le.mpr a]
  · simp [label,level,l]
theorem stepLevel (n j : ℕ) (b : Bool) :
    level n (b,j+1)=level n (b,j)+level n (b,1) := by simp [level,mul_add]
theorem bridge {n : ℕ} (e : Tone) (p : 0<e.2) :
    ∃ r : ℕ, level n e-4 = 4+8*r := by
  have t := lowLevel (n:=n) p
  have m : level n e%8=0 := by unfold level;rw [mul_assoc];omega
  exact ⟨(level n e-8)/8,by omega⟩
structure Board where
 C : Finset ℤ
 e : ℤ → Tone
 A : ℤ → ℂ
 N : ℕ
 K : ℕ
 good : sound C e A
 deg : ∀ i ∈ C, (e i).2 ≤ N
 fit : ∀ i ∈ C, i.natAbs ≤ K
 high : ∀ i ∈ C, level N (e i) ≤ K
 big : 16*(N+1) ≤ K
 pos : 1 ≤ N
theorem boardOf {H R : Signal} (h : represents H R) :
    ∃ b : Board, ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
    waveSum b.C b.e b.A rateH z w - waveSum b.C b.e b.A rateH 1 1 = H z w - H 1 1 ∧
    waveSum b.C b.e b.A rateR z w - waveSum b.C b.e b.A rateR 1 1 = R z w - R 1 1 := by
  obtain ⟨C,e,A,s,g⟩ := h
  let n := C.sup (fun i => (e i).2)+1
  let k := 16*(n+1)+C.sup Int.natAbs+C.sup (fun i => level n (e i))
  refine ⟨⟨C,e,A,n,k,s,?_,?_,?_,by unfold k;omega,by unfold n;omega⟩,g⟩
  · exact fun i hi => (Finset.le_sup (f:=fun i => (e i).2) hi).trans (Nat.le_succ _)
  · intro i hi;have := Finset.le_sup (f:=Int.natAbs) hi;unfold k;omega
  · intro i hi;have := Finset.le_sup (f:=fun i => level n (e i)) hi;unfold k;omega
namespace Board
variable (b : Board)
def ht (i : ℤ) : ℤ := level b.N (b.e i)
theorem tall {i} (h : i ∈ b.C) : 16 ≤ b.ht i := by
  unfold ht;exact_mod_cast lowLevel (n:=b.N) (b.good i h).2.1
def bottom (i : ℤ) : Wave := (i,0)
def topPt (i : ℤ) : Wave := (i,b.ht i)
def up (j : ℕ) : Wave := (0,j)
def raw (z w : ℂ) (i j : ℤ) :=
  if i=0 then (if 0<j ∧ j.natAbs ≤ b.K then value (label b.N j.natAbs) z w else 0)
  else if i ∈ b.C then
    if j=0 then 1 else if j=4 then b.A i * value (b.e i) z w
    else if j=b.ht i then value (b.e i) z w else 0
  else 0
def field (z w : ℂ) (p : Wave) :=
  if p.1<0 ∨ (p.1=0 ∧ p.2<0) then conj (b.raw z w (-p.1) (-p.2)) else b.raw z w p.1 p.2
def baseX := b.field 1 1
theorem refl (z w : ℂ) : RealField (b.field z w) := by
  intro p
  simp only [field,Prod.fst_neg,Prod.snd_neg,neg_neg]
  split_ifs <;> first | rfl | (solve | simp only [starRingEnd_self_apply]) | omega |
    (have a : p.1=0 := by omega
     have d : p.2=0 := by omega
     simp [a,d,raw])
theorem init (z w : ℂ) : Initial b.K (b.field z w) := by
  refine ⟨b.refl z w,by simp [field,raw],?_⟩
  have l := b.big
  have aux (i j : ℤ) (bad : ¬(i.natAbs≤b.K ∧ j.natAbs≤b.K)) : b.raw z w i j=0 := by
    unfold raw
    by_cases h : i ∈ b.C
    · have a := b.fit i h
      have c : b.ht i ≤ (b.K:ℤ) := by unfold ht;exact_mod_cast b.high i h
      have t := b.tall h
      split_ifs <;> first | rfl | omega
    split_ifs <;> first | rfl | omega
  intro p hp
  simp only [band,mem_ofPred_eq] at hp
  unfold field
  split
  · rw [aux _ _ (by simpa using hp),map_zero]
  exact aux _ _ hp
theorem vertical (z w : ℂ) {j : ℕ} (p : 0<j) (l : j ≤ b.K) :
    b.field z w (up j)=value (label b.N j) z w := by simp [field,up,raw,p,l]
theorem forceV (z w : ℂ) : b.field z w F4=1 := by
  have h := b.big
  rw [show F4=up 4 by rfl,b.vertical _ _ (by decide) (by omega)]
  simp [label,value]
theorem sites {i} (h : i ∈ b.C) (z w : ℂ) :
    b.field z w (bottom i)=1 ∧ b.field z w (edge i)=b.A i*value (b.e i) z w ∧
      b.field z w (b.topPt i)=value (b.e i) z w := by
  have a := (b.good i h).1.1
  have d := b.tall h
  simp [field,raw,bottom,edge,topPt,h,show ¬i<0 by omega,show i≠0 by omega,
    show b.ht i ≠ 0 by omega,show b.ht i ≠ 4 by omega]
theorem unitV (k : Tone) {z w : ℂ} (p : ‖z‖=1) (q : ‖w‖=1) : ‖value k z w‖=1 := by
  unfold value;split <;> simp [p,q]
theorem powers {z w : ℂ} (p : ‖z‖=1) (q : ‖w‖=1) :
    ∀ k, ‖b.field z w k‖=‖b.baseX k‖ := by
  have e (i j) : ‖b.raw z w i j‖=‖b.raw 1 1 i j‖ := by
    unfold raw;split_ifs <;> simp only [norm_mul,unitV _ p q,unitV _ norm_one norm_one]
  intro k;unfold baseX field;split <;> simp only [Complex.norm_conj,e]
end Board
end XU
end

-- Source module Wires
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
namespace Board
variable (b : Board) {z w : ℂ} {i j : ℤ}
def steady (a : Key) := ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
    Link.prod (b.field z w) a = Link.prod b.baseX a
def buy := (Box b.K ×ˢ Box b.K).filter b.steady
abbrev Near := Shell b.K b.buy b.baseX
def main := base b.buy (b.init 1 1)
def triple (u : NS.Field) (a : Key) := u a.1*u a.2*u (-(a.1+a.2))
theorem edgeLock :
    ∀ᶠ u in 𝓝 b.main, ∀ a, b.steady a → triple u.state a=triple b.baseX a := by
  have E : ∀ᶠ u in 𝓝 b.main, ∀ a ∈ b.buy, triple u.state a=triple b.baseX a := by
    apply (eventually_all_finite b.buy.finite_toSet).mpr
    intro a ha
    have H := pin b.main (fun u => triple u.state a)
      (((shellCont a.1).mul (shellCont a.2)).mul (shellCont _)) (fun u => by
        simp only [triple,norm_mul,u.agrees.1,main,base])
    filter_upwards [H] with u hu
    exact hu (u.agrees.2.2.2 _ ha)
  filter_upwards [E] with u hu a ha
  by_cases h : a ∈ Box b.K ×ˢ Box b.K
  · exact hu _ (Finset.mem_filter.mpr ⟨h,ha⟩)
  simp only [Finset.mem_product,memBox,not_and] at h
  have g : Initial b.K b.baseX := b.init 1 1
  by_cases p : a.1 ∈ band b.K
  · simp [triple,u.init.2.2 _ (h p),g.2.2 _ (h p)]
  simp [triple,u.init.2.2 _ p,g.2.2 _ p]
theorem vk {j : ℕ} (p : 0<j) (l : j ≤ b.K) : b.baseX (up j)=1 := by
  rw [baseX,b.vertical _ _ p l];simp [value]
theorem unitUp (u : b.Near) {j : ℕ} (p : 0<j) (l : j ≤ b.K) : ‖u.state (up j)‖=1 := by
  rw [u.agrees.1,b.vk p l,norm_one]
theorem normCancel {a : ℂ} (h : ‖a‖=1) : a*conj a=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h];norm_num
theorem sumUp (a d : ℕ) : up a+up d=up (a+d) := by ext <;>simp [up]
def Locked (u : b.Near) := ∀ a, b.steady a → triple u.state a=triple b.baseX a
theorem rule {u : b.Near} (g : b.Locked u) {a d : ℕ} (p : 0<a) (q : 0<d) (l : a+d ≤ b.K)
    (e : ∀ z w, value (label b.N (a+d)) z w = value (label b.N a) z w*value (label b.N d) z w) :
    u.state (up (a+d))=u.state (up a)*u.state (up d) := by
  have baseP : triple b.baseX (up a,up d)=1 := by
    simp only [triple,sumUp,baseX,b.refl 1 1 (up (a+d))]
    change b.baseX (up a)*b.baseX (up d)*conj (b.baseX (up (a+d)))=1
    rw [b.vk p (by omega),b.vk q (by omega),b.vk (by omega) l,map_one,one_mul,one_mul]
  have st : b.steady (up a,up d) := by
    intro z w hz hw
    change (triple _ _).re=(triple _ _).re
    rw [baseP]
    simp only [triple,sumUp,b.refl z w (up (a+d)),b.vertical _ _ p (by omega),b.vertical _ _ q (by omega),
      b.vertical _ _ (by omega : 0<a+d) l,← e,normCancel (unitV _ hz hw)]
  have eq := (g _ st).trans baseP
  simp only [triple,sumUp,u.init.1 (up (a+d))] at eq
  apply mul_right_cancel₀ (show conj (u.state (up (a+d))) ≠ 0 by
    rw [← norm_ne_zero_iff,Complex.norm_conj,b.unitUp _ (by omega) l];norm_num)
  exact (normCancel (b.unitUp _ (by omega) l)).trans eq.symm

def gen (t : Bool) := up (16*(if t then 1 else b.N+1))
theorem baseHeight (t : Bool) : b.baseX (b.gen t)=1 :=
  b.vk (by split <;> omega) (by have := b.big;split <;> omega)
theorem genUnit (u : b.Near) (t : Bool) : ‖u.state (b.gen t)‖=1 := by
  rw [u.agrees.1,b.baseHeight,norm_one]
theorem multiples {u : b.Near} (g : b.Locked u) (t : Bool) (k : ℕ)
    (p : 0<k) (d : k ≤ b.N) (l : level b.N (t,k) ≤ b.K) :
    u.state (up (level b.N (t,k)))=u.state (b.gen t)^k := by
  induction k,p using Nat.le_induction with
  | base => simp [level,gen]
  | succ k p ih =>
    have r := lowLevel (n:=b.N) (e:=(t,k)) p
    have s := lowLevel (n:=b.N) (e:=(t,1)) (by simp)
    rw [stepLevel] at l ⊢
    rw [b.rule g (by omega) (by omega) l,ih (by omega) (by omega),pow_succ]
    · simp [level,gen]
    intro z w
    rw [←stepLevel,levelLabel (e:=(t,k+1)) (by simp) d,
      levelLabel (e:=(t,k)) p (by change k≤_;omega),
      levelLabel (e:=(t,1)) (by simp) b.pos]
    cases t <;> simp [value,pow_succ]
end Board
end XU
end

-- Source module Pins
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
namespace Board
variable (b : Board) {z w : ℂ} {i j : ℤ}
theorem atF : ∀ᶠ u in 𝓝 b.main, u.state F4=1 := by
  filter_upwards [pin b.main (fun u => u.state F4) (shellCont F4) (fun u => u.agrees.1 F4)] with u h
  exact (h u.agrees.2.1).trans (b.forceV 1 1)
theorem fixed {u : b.Near} (g : b.Locked u) (f : u.state F4=1) (r : ℕ)
    (l : 4+8*r≤b.K) : u.state (up (4+8*r))=1 := by
  induction r with
  | zero => exact f
  | succ r ih =>
    rw [show 4+8*(r+1)=4+8*r+8 by omega] at l ⊢
    have d : u.state (up (4+4))=1 := by
      rw [b.rule g (by decide) (by decide) (by omega),show up 4=F4 by rfl,f,one_mul]
      simp [label,value]
    rw [b.rule g (by omega) (by decide) l,ih (by omega),one_mul]
    · exact d
    intro z w
    simp [label,value,show (4+8*r+8)%16≠0 by omega,show (4+8*r)%16≠0 by omega]
def highKey (i : ℤ) : Key := (bottom i,up (level b.N (b.e i)))
def lowKey (i : ℤ) : Key := (edge i,up (level b.N (b.e i)-4))
theorem addH (i : ℤ) : bottom i + up (level b.N (b.e i)) = b.topPt i := by
  simp [bottom,up,topPt,ht]
theorem addL (h : i ∈ b.C) : edge i + up (level b.N (b.e i)-4) = b.topPt i := by
  have t := lowLevel (n:=b.N) (b.good i h).2.1
  ext <;> simp [edge,up,topPt,ht] <;> omega
theorem wires (h : i ∈ b.C) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    triple (b.field z w) (b.highKey i) = 1 ∧ triple (b.field z w) (b.lowKey i) = b.A i := by
  have t := lowLevel (n:=b.N) (b.good i h).2.1
  have l := b.high i h
  obtain ⟨r,er⟩ := bridge (n:=b.N) _ (b.good i h).2.1
  have aux : b.field z w (up (level b.N (b.e i)-4))=1 := by
    rw [b.vertical _ _ (by omega) (by omega),er]
    simp [label,value,show (4+8*r)%16≠0 by omega]
  obtain ⟨a,c,d⟩ := b.sites h z w
  simp only [triple,highKey,lowKey,b.addH,b.addL h,b.refl z w (b.topPt i),aux,a,c,d,
    b.vertical _ _ (by omega : 0<level b.N (b.e i)) l, levelLabel (b.good i h).2.1 (b.deg i h),
    one_mul,mul_one,mul_assoc,normCancel (unitV _ hz hw),and_self]
theorem stW (h : i ∈ b.C) : b.steady (b.highKey i) ∧ b.steady (b.lowKey i) := by
  constructor <;> intro z w hz hw <;> apply congrArg Complex.re
  · exact (b.wires h hz hw).1.trans (b.wires h norm_one norm_one).1.symm
  · exact (b.wires h hz hw).2.trans (b.wires h norm_one norm_one).2.symm
theorem atEdge {u : b.Near} (g : b.Locked u) (f : u.state F4=1) (h : i ∈ b.C) :
    ratio u.state (edge i) = b.A i * value (b.e i) (u.state (b.gen true)) (u.state (b.gen false)) := by
  have a := (g _ (b.stW h).1).trans (b.wires h norm_one norm_one).1
  have c := (g _ (b.stW h).2).trans (b.wires h norm_one norm_one).2
  have l := b.high i h
  have s : u.state (up (level b.N (b.e i)))= value (b.e i) (u.state (b.gen true)) (u.state (b.gen false)) := by
    rw [b.multiples g (b.e i).1 (b.e i).2 (b.good i h).2.1 (b.deg i h) l]
    unfold value;cases (b.e i).1 <;> rfl
  obtain ⟨r,er⟩ := bridge (n:=b.N) _ (b.good i h).2.1
  simp only [triple,highKey,lowKey,b.addH,b.addL h,s] at a c
  simp only [er,b.fixed g f r (by omega),mul_one] at a c
  have e : u.state (bottom i)*conj (u.state (bottom i))=1 := by
    apply normCancel
    rw [u.agrees.1,baseX,(b.sites h _ _).1,norm_one]
  rw [ratio,show below (edge i)=bottom i by rfl,← c]
  linear_combination -u.state (edge i)*conj (u.state (bottom i))*a +
    u.state (edge i)*u.state (-(b.topPt i))*value (b.e i) (u.state (b.gen true)) (u.state (b.gen false))*e
end Board
end XU
end

-- Source module Disc
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
namespace Board
variable (b : Board) {z w : ℂ} {i j : ℤ}
def arc (t : ℝ) : ℂ := ⟨Real.sqrt (1-t^2),t⟩
theorem arc0 : arc 0=1 := by apply Complex.ext <;> simp [arc]
theorem arcUnit {t : ℝ} (p : 0 ≤ t) (l : t≤1) : ‖arc t‖=1 := by
  have g : ‖arc t‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [arc,←pow_two,Real.sq_sqrt (show 0≤1-t^2 by nlinarith)]
    ring
  nlinarith [norm_nonneg (arc t)]
def path (v : ℝ × ℝ) := b.field (arc v.1) (arc v.2)
theorem path0 : b.path 0=b.baseX := by simp [path,arc0,baseX]
theorem lip (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t in 𝓝 (0:ℝ × ℝ), Sob m (C*‖t‖) (b.path t-b.path 0) := by
  let f := b.path
  have G : DifferentiableAt ℝ arc 0 := by
    have d := ((differentiableAt_const (1:ℝ) (x:=(0:ℝ))).sub (differentiableAt_id.pow 2)).sqrt (by norm_num)
    have e : arc = fun t : ℝ => (Real.sqrt (1-t^2):ℂ)+(t:ℂ)*Complex.I := by
      funext t;apply Complex.ext <;> simp [arc]
    rw [e]
    exact (Complex.ofRealCLM.differentiableAt.comp _ d).add (Complex.ofRealCLM.differentiableAt.mul_const _)
  have V (e : Tone) : DifferentiableAt ℝ (fun t : ℝ × ℝ => value e (arc t.1) (arc t.2)) 0 := by
    unfold value
    split
    · exact (G.comp (0:ℝ × ℝ) differentiableAt_fst).pow _
    exact (G.comp (0:ℝ × ℝ) differentiableAt_snd).pow _
  have B (i j : ℤ) : DifferentiableAt ℝ (fun t : ℝ × ℝ => b.raw (arc t.1) (arc t.2) i j) 0 := by
    unfold raw
    split_ifs <;> first | exact V _ | exact (V _).const_mul _ | exact differentiableAt_const _
  have H (p : Wave) : ∃ c : ℝ, 0<c ∧ ∀ᶠ t in 𝓝 (0:ℝ × ℝ), ‖f t p-f 0 p‖ ≤ c*‖t‖ := by
    have e : DifferentiableAt ℝ (fun t => f t p) 0 := by
      unfold f path field
      split_ifs <;> first | exact B _ _ | exact (B _ _).star
    obtain ⟨c,p,h⟩ := e.isBigO_sub.exists_pos
    exact ⟨c,p,by simpa only [sub_zero] using h.bound⟩
  choose c u E using H
  let D := ∑ p ∈ Box b.K, (c p*W m p)^2
  have N : 0≤D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt D+1,by positivity,?_⟩
  filter_upwards [(eventually_all_finite (Box b.K).finite_toSet
    (p:=fun p t => ‖f t p-f 0 p‖ ≤ c p*‖t‖)).mpr (fun p _ => E p)] with t ht
  apply finiteSob (K:=b.K) _ (by positivity)
  · calc
      _ ≤ ∑ p ∈ Box b.K, (c p*W m p)^2*‖t‖^2 := by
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
    simp [path,(b.init _ _).2.2 p hp]

end Board
end XU
end

-- Source module Geometry
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
namespace Board
variable (b : Board) {z w : ℂ} {i j : ℤ}
def live (p : Wave) := b.baseX p ≠ 0
theorem mirror {p : Wave} (h : b.live p) : b.live (-p) := by
  unfold live baseX at *
  rw [b.refl 1 1 p];simpa using h
def heights (i j : ℤ) := j=0 ∨ j=4 ∨ j=b.ht i
theorem siteP {p : Wave} (h : b.live p) (e : 0<p.1) : p.1 ∈ b.C ∧ b.heights p.1 p.2 := by
  simp [live,baseX,field,raw,show ¬ p.1<0 by omega,e.ne'] at h
  unfold heights
  split_ifs at h <;> first | contradiction | tauto
theorem parity {p : Wave} (h : b.live p) : p.1=0 ∨ p.1%2=1 := by
  rcases lt_trichotomy p.1 0 with e|e|e
  · have := (b.good _ (b.siteP (b.mirror h) (by simp [e])).1).1.2
    simp only [Prod.fst_neg] at this;omega
  · exact Or.inl e
  exact Or.inr (b.good _ (b.siteP h e).1).1.2
def shape (s : ClassSet) := ∃ i ∈ b.C, (edge i,-below (edge i)) ∈ s ∨
    b.highKey i ∈ s ∨ b.lowKey i ∈ s
theorem geometry {p q r : Wave} (a : b.live p) (c : b.live q) (d : b.live r)
    (e : p+q+r=0) (n : 0<p.1) (v : r.1=0) :
    b.shape (orbit p q r) := by
  have E := e
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at E
  obtain ⟨i,h⟩ := b.siteP a n
  have k := (b.siteP (b.mirror c) (by rw [Prod.fst_neg];omega)).2
  rw [Prod.fst_neg,Prod.snd_neg,show -q.1=p.1 by omega] at k
  have nz : r.2≠0 := by
    intro u
    exact d (by rw [show r=0 from Prod.ext v u];exact (b.init 1 1).2.1)
  have t := b.tall i
  have H : b.ht p.1 = (level b.N (b.e p.1):ℤ) := rfl
  have L : (↑(level b.N (b.e p.1)-4):ℤ)=b.ht p.1-4 := by omega
  refine ⟨p.1,i,?_⟩
  unfold heights at h k
  rcases h with h|h|h <;> rcases k with k|k|k <;> try omega
  · left;simp only [orbit,Finset.mem_insert,Finset.mem_singleton]
    right;right;right;right;right;right;right;right;left; simp only [Prod.ext_iff,highKey,lowKey,up,bottom,edge,below,Prod.fst_neg,Prod.snd_neg,L,←H,true_and,and_true];omega
  · right;left;simp only [orbit,Finset.mem_insert,Finset.mem_singleton]
    right;left; simp only [Prod.ext_iff,highKey,lowKey,up,bottom,edge,below,Prod.fst_neg,Prod.snd_neg,L,←H,true_and,and_true];omega
  · left;simp only [orbit,Finset.mem_insert,Finset.mem_singleton]
    left; simp only [Prod.ext_iff,highKey,lowKey,up,bottom,edge,below,Prod.fst_neg,Prod.snd_neg,L,←H,true_and,and_true];omega
  · right;right;simp only [orbit,Finset.mem_insert,Finset.mem_singleton]
    right;left; simp only [Prod.ext_iff,highKey,lowKey,up,bottom,edge,below,Prod.fst_neg,Prod.snd_neg,L,←H,true_and,and_true];omega
  · right;left;simp only [orbit,Finset.mem_insert,Finset.mem_singleton]
    right;right;right;right;right;right;right;right;right;left; simp only [Prod.ext_iff,highKey,lowKey,up,bottom,edge,below,Prod.fst_neg,Prod.snd_neg,L,←H,true_and,and_true];omega
  · right;right;simp only [orbit,Finset.mem_insert,Finset.mem_singleton]
    right;right;right;right;right;right;right;right;right;left; simp only [Prod.ext_iff,highKey,lowKey,up,bottom,edge,below,Prod.fst_neg,Prod.snd_neg,L,←H,true_and,and_true];omega
theorem sorted {p q r : Wave} (a : b.live p) (c : b.live q) (d : b.live r)
    (e : p+q+r=0) (n : p.1 ≠ 0 ∨ q.1 ≠ 0) : b.shape (orbit p q r) := by
  have P := b.parity a
  have Q := b.parity c
  have R := b.parity d
  have E := congrArg Prod.fst e
  simp only [Prod.fst_add,Prod.fst_zero] at E
  have X : (0<p.1 ∧ r.1=0) ∨ (0<q.1 ∧ r.1=0) ∨ (0<q.1 ∧ p.1=0) ∨
      (0<r.1 ∧ p.1=0) ∨ (0<r.1 ∧ q.1=0) ∨ (0<p.1 ∧ q.1=0) := by omega
  rcases X with h|h|h|h|h|h
  · exact b.geometry a c d e h.1 h.2
  · rw [←orbitSwap];exact b.geometry c a d (by rw [←e];abel) h.1 h.2
  · rw [←orbitRoll];exact b.geometry c d a (by rw [←e];abel) h.1 h.2
  · rw [←orbitRoll,←orbitSwap];exact b.geometry d c a (by rw [←e];abel) h.1 h.2
  · rw [←orbitRoll,←orbitRoll];exact b.geometry d a c (by rw [←e];abel) h.1 h.2
  rw [←orbitRoll,←orbitRoll,←orbitSwap];exact b.geometry a d c (by rw [←e];abel) h.1 h.2
end Board
end XU
end

-- Source module Sums
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
namespace Board
variable (b : Board) {z w : ℂ} {i j : ℤ}
def edges := b.C.biUnion (fun i => ec (edge i))
def pairs := b.C.biUnion (fun i => pairE (edge i))
theorem visible {p : Wave} (e : ¬b.live p) {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) :
    b.field z w p=0 := by
  rw [← norm_eq_zero,b.powers hz hw,norm_eq_zero]
  exact not_ne_iff.mp e
theorem outside (a : Key) (ha : a ∉ b.edges) (hn : det a.1 a.2 ≠ 0) : b.steady a := by
  have vanish (p) (h : ¬b.live p) : b.baseX p=0 := not_ne_iff.mp h
  by_cases x : b.live a.1
  case neg => intro z w hz hw;simp [Link.prod,b.visible x hz hw,vanish _ x]
  by_cases y : b.live a.2
  case neg => intro z w hz hw;simp [Link.prod,b.visible y hz hw,vanish _ y]
  by_cases v : b.live (-(a.1+a.2))
  case neg => intro z w hz hw;simp only [Link.prod,b.visible v hz hw,vanish _ v,mul_zero]
  have g : Triangle a.1 a.2 (-(a.1+a.2)) := ⟨add_neg_cancel _,hn⟩
  have prop {k : Key} (m : k ∈ cls a) (h : b.steady k) : b.steady a := by
    intro z w hz hw
    have e := h z w hz hw
    rw [g.same (b.refl z w) m,baseX,g.same (b.refl 1 1) m] at e
    exact e
  obtain ⟨i,hi,h|h|h⟩ := b.sorted x y v g.closed (by
    by_contra! h;simp [det,h.1,h.2] at hn)
  · have eq := (clsMem g.closed).mp h
    have d := (clsMem (a:=(edge i,-below (edge i))) (edgeClose (edge i))).mp (by simp [orbit])
    exact (ha (Finset.mem_biUnion.mpr ⟨i,hi,by unfold ec;rw [←d,eq];exact memSelf a⟩)).elim
  · exact prop h (b.stW hi).1
  exact prop h (b.stW hi).2
theorem valid (h : i ∈ b.C) : Anchor.valid (edge i) := validE (b.good i h).1
theorem paired {p : Wave} (a : b.live p) (c : b.live (F4-p)) (n : 0<p.1) :
    p ∈ b.pairs ∧ F4-p ∈ b.pairs := by
  obtain ⟨h,e⟩ := b.siteP a n
  have f := (b.siteP (b.mirror c) (by simp [F4,force,n])).2
  simp [F4,force,heights] at f
  unfold heights at e
  have t := b.tall h
  have l : p.2=4 := by omega
  constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨p.1,h,?_⟩ <;>
    simp [pairE,edge,below,Prod.ext_iff,F4,force,l]
theorem injection {u : NS.Field} (ru : RealField u) (n : ∀ p, ‖u p‖=‖b.baseX p‖) :
    (adv u F4).re=∑ i ∈ b.C, rateH i*(ratio u (edge i)).re := by
  rw [adv,tsum_eq_sum (s:=b.pairs) _]
  · unfold pairs
    rw [Finset.sum_biUnion,Complex.re_sum]
    · exact Finset.sum_congr rfl fun i h => totalI (b.valid h) ru
    intro i hi j hj ne
    exact pdis (b.valid hi) (b.valid hj) (fun e => ne (congrArg Prod.fst e))
  intro p hp
  have zero {k} (d : ¬b.live k) : u k=0 := by
    rw [←norm_eq_zero,n,norm_eq_zero];exact not_ne_iff.mp d
  by_cases a : b.live p
  case neg => simp [NS.term,zero a]
  by_cases c : b.live (F4-p)
  case neg => simp [NS.term,zero c]
  rcases lt_trichotomy p.1 0 with f|f|f
  · have r := (b.paired (p:=F4-p) c (by simpa using a) (by simp [F4,force,f])).2
    exact (hp (by simpa using r)).elim
  · simp [NS.term,kernel,det,F4,force,f]
  exact (hp (b.paired a c f).1).elim
theorem fullR {u : NS.Field} (ru : RealField u) (f : u F4=1) :
    ∑ a ∈ b.edges, NS.tri energy u u u a = ∑ i ∈ b.C, rateR i*(ratio u (edge i)).re := by
  unfold edges
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    have he := b.valid hi
    rw [rateR,←massEdge he,massT,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    change coeff a * Link.prod u a = _
    rw [(edgeTri he.1).same ru ha,ru (below (edge i)),ru F4,f,map_one,mul_one];rfl
  intro i hi j hj ne
  exact edis (b.valid hi) (b.valid hj) (fun e => ne (congrArg Prod.fst e))
def Reads (u : NS.Field) (z w : ℂ) :=
  ∀ i ∈ b.C, ratio u (edge i)=b.A i * value (b.e i) z w
theorem family (z w : ℂ) : b.Reads (b.field z w) z w := by
  intro i hi
  rw [ratio,show below (edge i)=bottom i by rfl,(b.sites hi z w).1,(b.sites hi z w).2.1,map_one,mul_one]
theorem obs {u : NS.Field} (hu : Initial b.K u) (f : u F4=1)
    (n : ∀ p, ‖u p‖=‖b.baseX p‖) (s : ∀ a, b.steady a → Link.prod u a=Link.prod b.baseX a)
    (r : b.Reads u z w) :
    (adv u F4).re-(adv b.baseX F4).re=
      waveSum b.C b.e b.A rateH z w-waveSum b.C b.e b.A rateH 1 1 ∧
    rawT u-rawT b.baseX=
      waveSum b.C b.e b.A rateR z w-waveSum b.C b.e b.A rateR 1 1 := by
  have hb : Initial b.K b.baseX := b.init 1 1
  have aux {x : NS.Field} {z w : ℂ} (e : b.Reads x z w) (t : ℤ → ℝ) :
      ∑ i ∈ b.C, t i * (ratio x (edge i)).re=waveSum b.C b.e b.A t z w := by
    exact Finset.sum_congr rfl fun i h => by rw [e i h]
  have B : b.Reads b.baseX 1 1 := b.family 1 1
  constructor
  · rw [b.injection hu.1 n,b.injection hb.1 (fun _ => rfl),aux r,aux B]
  have du := dec0 hu
  have db := dec0 hb
  have F : b.baseX F4=1 := b.forceV _ _
  change (∑' a, NS.tri energy u u u a) - ∑' a, NS.tri energy b.baseX b.baseX b.baseX a = _
  rw [← (triSum NS.ge du du du).tsum_sub (triSum NS.ge db db db),tsum_eq_sum (s:=b.edges) _,
    Finset.sum_sub_distrib,b.fullR hu.1 f,b.fullR hb.1 F,aux r,aux B]
  intro a ha
  change coeff a * Link.prod u a - coeff a * Link.prod b.baseX a = 0
  by_cases hn : det a.1 a.2 = 0
  · simp [coeff,kernel,hn]
  rw [s a (b.outside a ha hn),sub_self]
end Board
end XU
end

-- Source module Cusp
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 420000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
namespace Board
variable (b : Board) {z w : ℂ} {i j : ℤ}
variable {p q : ℕ}
def Encodes (p q : ℕ) := ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
    waveSum b.C b.e b.A rateH z w - waveSum b.C b.e b.A rateH 1 1 = z.im^p-w.im^q ∧
    waveSum b.C b.e b.A rateR z w - waveSum b.C b.e b.A rateR 1 1 = w.im
theorem synthesis (hq : 0<q) (hp : q≤p) : ∃ b : Board, b.Encodes p q := by
  obtain ⟨B,h⟩ := boardOf (target p q)
  exact ⟨B,fun z w a c => by simpa [zero_pow hq.ne',zero_pow (hq.trans_le hp).ne'] using h z w a c⟩
theorem matchAt (h : b.Encodes p q) (a : ‖z‖=1) (c : ‖w‖=1) (e : z.im^p=w.im^q) :
    Match b.buy (b.field z w) b.baseX ∧ rawT (b.field z w)-rawT b.baseX=w.im := by
  have n := b.powers a c
  obtain ⟨m,r⟩ := b.obs (b.init z w) (b.forceV _ _) n (fun _ s => s _ _ a c) (b.family z w)
  obtain ⟨t,v⟩ := h _ _ a c
  rw [t,e,sub_self] at m
  have f : b.baseX F4=1 := b.forceV _ _
  exact ⟨⟨n,congrArg Complex.re ((b.forceV z w).trans f.symm),sub_eq_zero.mp m,
    fun k hk => (Finset.mem_filter.mp (show k ∈ b.buy from hk)).2 _ _ a c⟩,r.trans v⟩
theorem power (p : ℕ) (hq : 0<q) {x : ℝ} (t : 0≤x) :
    (x^((p:ℝ)/q))^q=x^p := by
  rw [←Real.rpow_mul_natCast t,div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
theorem exactCusp (h : b.Encodes p q) (hq : 0<q) :
    ∀ᶠ u in 𝓝 b.main, |rawT u.state-rawT b.baseX|=|(u.state (b.gen true)).im|^((p:ℝ)/q) := by
  filter_upwards [b.edgeLock,b.atF] with u g f
  let z := u.state (b.gen true)
  let w := u.state (b.gen false)
  obtain ⟨m,r⟩ := b.obs (z:=z) (w:=w) u.init f u.agrees.1
    (fun k s => congrArg Complex.re (g k s)) (fun _ i => b.atEdge g f i)
  obtain ⟨t,v⟩ := h z w (b.genUnit _ _) (b.genUnit _ _)
  have e : (adv u.state F4).re=(adv b.baseX F4).re := u.agrees.2.2.1
  rw [e,sub_self,t] at m
  rw [r,v]
  apply (pow_left_inj₀ (abs_nonneg _) (by positivity) hq.ne').mp
  rw [power p hq (abs_nonneg _),←abs_pow,←abs_pow,←sub_eq_zero.mp m.symm]
theorem upper (h : b.Encodes p q) (hq : 0<q) (m : ℕ) :
    ∀ᶠ d in small, ∀ u : b.Near, Sob m d (u.state-b.baseX) →
      |rawT u.state-rawT b.baseX| ≤ d^((p:ℝ)/q) := by
  obtain ⟨r,r0,A⟩ := Metric.eventually_nhds_iff.mp (b.exactCusp h hq)
  filter_upwards [Ioo_mem_nhdsGT r0] with d hd u hu
  have hx : Initial b.K b.baseX := b.init 1 1
  have j : dist u b.main ≤ d := shellNear u hx (m:=m) (d:=d) hu
  have T := A (y:=u) (j.trans_lt hd.2)
  rw [T]
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
  have e := Complex.abs_im_le_norm (u.state (b.gen true)-b.baseX (b.gen true))
  rw [Complex.sub_im,b.baseHeight,Complex.one_im,sub_zero] at e
  have D : ‖u.state (b.gen true)-b.baseX (b.gen true)‖ * W m (b.gen true) ≤ d := hu.le (b.gen true)
  rw [b.baseHeight] at D
  exact e.trans ((le_mul_of_one_le_right (norm_nonneg _) (w1 m (b.gen true))).trans D)
theorem lower (h : b.Encodes p q) (hq : 0<q) (hp : q≤p) (m : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ d in small, ∃ u : b.Near, Sob m d (u.state-b.baseX) ∧
      |rawT u.state-rawT b.baseX|=c*d^((p:ℝ)/q) := by
  let r := (p:ℝ)/q
  have r1 : 1 ≤ r := by
    apply (le_div_iff₀ (by positivity : 0<(q:ℝ))).mpr
    rw [one_mul];exact_mod_cast hp
  obtain ⟨C,c,H⟩ := b.lip m
  obtain ⟨s,s0,A⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨(1/C)^r,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0<min 1 s * C by positivity)] with d hd
  let t := d/C
  have t0 : 0<t := div_pos hd.1 c
  have L := lt_min_iff.mp ((div_lt_iff₀ c).mpr hd.2)
  have g : 0<t^r := by positivity
  have l := Real.rpow_le_self_of_le_one t0.le L.1.le r1
  have a := arcUnit t0.le L.1.le
  have v := arcUnit g.le (l.trans L.1.le)
  obtain ⟨M,R⟩ := b.matchAt h a v (power p hq t0.le).symm
  let u : b.Near := ⟨_,b.init _ _,M⟩
  refine ⟨u,?_,?_⟩
  · have E : ‖(t,t^r)‖=t := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos t0,abs_of_pos g,max_eq_left l]
    have B := A (y:=(t,t^r)) (by rw [dist_zero_right,E];exact L.2)
    rw [E,show C*t=d by unfold t;field_simp,b.path0] at B
    exact B
  change |rawT (b.field _ _)-rawT b.baseX|=(1/C)^r*d^r
  rw [R,←Real.mul_rpow (by positivity) hd.1.le,one_div,inv_mul_eq_div]
  exact abs_of_pos g
end Board
end XU
end

-- Source module Spectrum
noncomputable section
namespace XU
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
theorem realize (p q : ℕ) (hq : 0<q) (hp : q≤p) :
    ∃ (K : ℕ) (J : Finset Key) (x : NS.Field), Initial K x ∧
      ∀ (ν : ℝ) (m : ℕ), 0<ν → 12≤m → ForecastRate K m ν J x ((p:ℝ)/q) := by
  obtain ⟨b,h⟩ := Board.synthesis hq hp
  have B : Initial b.K b.baseX := b.init 1 1
  refine ⟨b.K,b.buy,b.baseX,B,?_⟩
  intro ν m hv hm
  apply viaWidth hv hm B
  intro w mx
  obtain ⟨c,pc,H⟩ := b.lower h hq hp m
  refine ⟨c,1,pc,one_pos,?_⟩
  filter_upwards [H,b.upper h hq m,self_mem_nhdsWithin] with d hd hu (pd : 0<d)
  obtain ⟨u,F,R⟩ := hd
  constructor
  · rw [←R]
    exact (mx d).2 (reached u (m:=m) (d:=d) F)
  rw [one_mul]
  rcases (mx d).1 with ⟨l,_⟩|⟨v,hv',e⟩
  · exact (l.asymm pd).elim
  rw [←e]
  exact hu ⟨wire v,hv'.1,hv'.2.1⟩ hv'.2.2
theorem spectrum (hv : 0<ν) (hm : 12≤m) (r : ℝ) :
    (∃ (K : ℕ) (J : Finset Key) (x : NS.Field), Initial K x ∧ ForecastRate K m ν J x r) ↔
    ∃ p q : ℕ, 0<q ∧ q≤p ∧ r=(p:ℝ)/q := by
  constructor
  · rintro ⟨K,J,x,h,e⟩
    obtain o|⟨p,q,f,g,t⟩ := higherRates hv hm h J
    · exact (disjointRate e o).elim
    exact ⟨p,q,f,g,uniqueRate e t⟩
  rintro ⟨p,q,f,g,rfl⟩
  obtain ⟨K,J,x,h,e⟩ := realize p q f g
  exact ⟨K,J,x,h,e ν m hv hm⟩
end XU
end
