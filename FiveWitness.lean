module

public import FiveRates

@[expose] public section

-- Source module Modes
noncomputable section
namespace Quint
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
abbrev Ang := Fin 8 → ℂ
def amp (i : Fin 8) : ℂ :=
  if i=1 then 17/64*Complex.I else if i=4 then -75/64*Complex.I else
  if i=6 then 425/144*Complex.I else if i=7 then -425/8736*Complex.I else 1
def site (i : Fin 8) : Wave := ![(1,-4),(1,0),(1,4),(3,-4),(3,0),(3,4),(4,0),(2,0)] i
def hit : Finset Wave := {(1,-4),(1,0),(1,4),(3,-4),(3,0),(3,4),(4,0),(2,0),(-1,4),(-1,0),(-1,-4),(-3,4),(-3,0),(-3,-4),(-4,0),(-2,0)}
def fld (z : Ang) (p : Wave) : ℂ :=
  if p=(1,-4) then (amp 0 * z 0) else
  if p=(1,0) then (amp 1 * z 1) else
  if p=(1,4) then (amp 2 * z 2) else
  if p=(3,-4) then (amp 3 * z 3) else
  if p=(3,0) then (amp 4 * z 4) else
  if p=(3,4) then (amp 5 * z 5) else
  if p=(4,0) then (amp 6 * z 6) else
  if p=(2,0) then (amp 7 * z 7) else
  if p=(-1,4) then conj (amp 0 * z 0) else
  if p=(-1,0) then conj (amp 1 * z 1) else
  if p=(-1,-4) then conj (amp 2 * z 2) else
  if p=(-3,4) then conj (amp 3 * z 3) else
  if p=(-3,0) then conj (amp 4 * z 4) else
  if p=(-3,-4) then conj (amp 5 * z 5) else
  if p=(-4,0) then conj (amp 6 * z 6) else
  if p=(-2,0) then conj (amp 7 * z 7) else
    0
def center := fld 1
def unit (z : Ang) := ∀ i, ‖z i‖=1
theorem ampNZ (i : Fin 8) : amp i≠0 := by
  unfold amp
  split_ifs <;> norm_num
theorem out {p} (h : p ∉ hit) (z : Ang) : fld z p=0 := by
  simp only [hit,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  simp only [fld,ite_eq_right h.1,ite_eq_right h.2.1,ite_eq_right h.2.2.1,ite_eq_right h.2.2.2.1,ite_eq_right h.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,ite_eq_right h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
theorem reflF (z : Ang) : RealField (fld z) := by
  intro p
  by_cases a : p ∈ hit
  · simp only [hit,Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num [fld,Prod.ext_iff]
  rw [out a,map_zero,out]
  intro t
  apply a
  rw [←neg_neg p]
  generalize -p = q at *
  simp only [hit,Finset.mem_insert,Finset.mem_singleton] at t ⊢
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide
theorem initial (z : Ang) : Initial 4 (fld z) := by
  refine ⟨reflF z,out (by decide) _,fun p hp => out (fun h => hp ?_) _⟩
  simp only [hit,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [band]
theorem normF (z : Ang) (u : unit z) (p) : ‖fld z p‖=‖center p‖ := by
  unfold center fld
  unfold unit at u
  simp only [apply_ite (fun x : ℂ => ‖x‖), norm_mul, Complex.norm_conj, u, Pi.one_apply,norm_one]
theorem atSite (z : Ang) (i : Fin 8) : fld z (site i) = amp i*z i := by
  fin_cases i <;> norm_num [site,fld,Prod.ext_iff]
def turn (y : NS.Field) : Ang := fun i => y (site i)/amp i
theorem turnUnit (y : NS.Field) (h : ∀ p, ‖y p‖=‖center p‖) : unit (turn y) := by
  intro i
  rw [turn,norm_div,h,center,atSite,Pi.one_apply,mul_one,div_self (norm_ne_zero_iff.mpr (ampNZ i))]
theorem recoverF (y : NS.Field) (r : RealField y) (h : ∀ p, ‖y p‖=‖center p‖) : y=fld (turn y) := by
  have E (i : Fin 8) : y (site i) = fld (turn y) (site i) := by
    rw [atSite,turn,mul_div_cancel₀ _ (ampNZ i)]
  funext p
  by_cases t : p∈hit
  · have j : ∃ i : Fin 8, p=site i ∨ p= -site i := by
      simp only [hit,Finset.mem_insert,Finset.mem_singleton] at t
      rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals decide
    obtain ⟨i,rfl|rfl⟩ := j
    · exact E _
    rw [r,reflF _ (site i),E]
  rw [out t,←norm_eq_zero,h,center,out t,norm_zero]
theorem expand {G : Type} [AddCommMonoid G] (f : Wave → G) :
    ∑ p ∈ hit, f p = f (1,-4)+f (1,0)+f (1,4)+f (3,-4)+f (3,0)+f (3,4)+f (4,0)+f (2,0)+f (-1,4)+f (-1,0)+f (-1,-4)+f (-3,4)+f (-3,0)+f (-3,-4)+f (-4,0)+f (-2,0) := by
  unfold hit
  simp only [Finset.sum_insert (by decide : ((1,-4) : Wave) ∉ ({(1,0),(1,4),(3,-4),(3,0),(3,4),(4,0),(2,0),(-1,4),(-1,0),(-1,-4),(-3,4),(-3,0),(-3,-4),(-4,0),(-2,0)} : Finset Wave))]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton];ac_rfl
end Quint
end

-- Source module Tables
noncomputable section
namespace Quint
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
theorem row0 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((1,-4),q))=
    (energy (-2,0)*kernel (1,-4) (1,4)*(((amp 0 * z 0))*((amp 2 * z 2))*(conj (amp 7 * z 7))).re)+(energy (-4,0)*kernel (1,-4) (3,4)*(((amp 0 * z 0))*((amp 5 * z 5))*(conj (amp 6 * z 6))).re)+(energy (-3,4)*kernel (1,-4) (2,0)*(((amp 0 * z 0))*((amp 7 * z 7))*(conj (amp 3 * z 3))).re)+(energy (2,0)*kernel (1,-4) (-3,4)*(((amp 0 * z 0))*(conj (amp 3 * z 3))*((amp 7 * z 7))).re)+(energy (3,4)*kernel (1,-4) (-4,0)*(((amp 0 * z 0))*(conj (amp 6 * z 6))*((amp 5 * z 5))).re)+(energy (1,4)*kernel (1,-4) (-2,0)*(((amp 0 * z 0))*(conj (amp 7 * z 7))*((amp 2 * z 2))).re) := by
  rw [expand]
  change (energy (-2,8)*kernel (1,-4) (1,-4)*(((amp 0 * z 0))*((amp 0 * z 0))*0).re)+(energy (-2,4)*kernel (1,-4) (1,0)*(((amp 0 * z 0))*((amp 1 * z 1))*0).re)+(energy (-2,0)*kernel (1,-4) (1,4)*(((amp 0 * z 0))*((amp 2 * z 2))*(conj (amp 7 * z 7))).re)+(energy (-4,8)*kernel (1,-4) (3,-4)*(((amp 0 * z 0))*((amp 3 * z 3))*0).re)+(energy (-4,4)*kernel (1,-4) (3,0)*(((amp 0 * z 0))*((amp 4 * z 4))*0).re)+(energy (-4,0)*kernel (1,-4) (3,4)*(((amp 0 * z 0))*((amp 5 * z 5))*(conj (amp 6 * z 6))).re)+(energy (-5,4)*kernel (1,-4) (4,0)*(((amp 0 * z 0))*((amp 6 * z 6))*0).re)+(energy (-3,4)*kernel (1,-4) (2,0)*(((amp 0 * z 0))*((amp 7 * z 7))*(conj (amp 3 * z 3))).re)+(energy (0,0)*kernel (1,-4) (-1,4)*(((amp 0 * z 0))*(conj (amp 0 * z 0))*0).re)+(energy (0,4)*kernel (1,-4) (-1,0)*(((amp 0 * z 0))*(conj (amp 1 * z 1))*0).re)+(energy (0,8)*kernel (1,-4) (-1,-4)*(((amp 0 * z 0))*(conj (amp 2 * z 2))*0).re)+(energy (2,0)*kernel (1,-4) (-3,4)*(((amp 0 * z 0))*(conj (amp 3 * z 3))*((amp 7 * z 7))).re)+(energy (2,4)*kernel (1,-4) (-3,0)*(((amp 0 * z 0))*(conj (amp 4 * z 4))*0).re)+(energy (2,8)*kernel (1,-4) (-3,-4)*(((amp 0 * z 0))*(conj (amp 5 * z 5))*0).re)+(energy (3,4)*kernel (1,-4) (-4,0)*(((amp 0 * z 0))*(conj (amp 6 * z 6))*((amp 5 * z 5))).re)+(energy (1,4)*kernel (1,-4) (-2,0)*(((amp 0 * z 0))*(conj (amp 7 * z 7))*((amp 2 * z 2))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row1 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((1,0),q))=
    0 := by
  rw [expand]
  change (energy (-2,4)*kernel (1,0) (1,-4)*(((amp 1 * z 1))*((amp 0 * z 0))*0).re)+(energy (-2,0)*kernel (1,0) (1,0)*(((amp 1 * z 1))*((amp 1 * z 1))*(conj (amp 7 * z 7))).re)+(energy (-2,-4)*kernel (1,0) (1,4)*(((amp 1 * z 1))*((amp 2 * z 2))*0).re)+(energy (-4,4)*kernel (1,0) (3,-4)*(((amp 1 * z 1))*((amp 3 * z 3))*0).re)+(energy (-4,0)*kernel (1,0) (3,0)*(((amp 1 * z 1))*((amp 4 * z 4))*(conj (amp 6 * z 6))).re)+(energy (-4,-4)*kernel (1,0) (3,4)*(((amp 1 * z 1))*((amp 5 * z 5))*0).re)+(energy (-5,0)*kernel (1,0) (4,0)*(((amp 1 * z 1))*((amp 6 * z 6))*0).re)+(energy (-3,0)*kernel (1,0) (2,0)*(((amp 1 * z 1))*((amp 7 * z 7))*(conj (amp 4 * z 4))).re)+(energy (0,-4)*kernel (1,0) (-1,4)*(((amp 1 * z 1))*(conj (amp 0 * z 0))*0).re)+(energy (0,0)*kernel (1,0) (-1,0)*(((amp 1 * z 1))*(conj (amp 1 * z 1))*0).re)+(energy (0,4)*kernel (1,0) (-1,-4)*(((amp 1 * z 1))*(conj (amp 2 * z 2))*0).re)+(energy (2,-4)*kernel (1,0) (-3,4)*(((amp 1 * z 1))*(conj (amp 3 * z 3))*0).re)+(energy (2,0)*kernel (1,0) (-3,0)*(((amp 1 * z 1))*(conj (amp 4 * z 4))*((amp 7 * z 7))).re)+(energy (2,4)*kernel (1,0) (-3,-4)*(((amp 1 * z 1))*(conj (amp 5 * z 5))*0).re)+(energy (3,0)*kernel (1,0) (-4,0)*(((amp 1 * z 1))*(conj (amp 6 * z 6))*((amp 4 * z 4))).re)+(energy (1,0)*kernel (1,0) (-2,0)*(((amp 1 * z 1))*(conj (amp 7 * z 7))*((amp 1 * z 1))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row2 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((1,4),q))=
    (energy (-2,0)*kernel (1,4) (1,-4)*(((amp 2 * z 2))*((amp 0 * z 0))*(conj (amp 7 * z 7))).re)+(energy (-4,0)*kernel (1,4) (3,-4)*(((amp 2 * z 2))*((amp 3 * z 3))*(conj (amp 6 * z 6))).re)+(energy (-3,-4)*kernel (1,4) (2,0)*(((amp 2 * z 2))*((amp 7 * z 7))*(conj (amp 5 * z 5))).re)+(energy (2,0)*kernel (1,4) (-3,-4)*(((amp 2 * z 2))*(conj (amp 5 * z 5))*((amp 7 * z 7))).re)+(energy (3,-4)*kernel (1,4) (-4,0)*(((amp 2 * z 2))*(conj (amp 6 * z 6))*((amp 3 * z 3))).re)+(energy (1,-4)*kernel (1,4) (-2,0)*(((amp 2 * z 2))*(conj (amp 7 * z 7))*((amp 0 * z 0))).re) := by
  rw [expand]
  change (energy (-2,0)*kernel (1,4) (1,-4)*(((amp 2 * z 2))*((amp 0 * z 0))*(conj (amp 7 * z 7))).re)+(energy (-2,-4)*kernel (1,4) (1,0)*(((amp 2 * z 2))*((amp 1 * z 1))*0).re)+(energy (-2,-8)*kernel (1,4) (1,4)*(((amp 2 * z 2))*((amp 2 * z 2))*0).re)+(energy (-4,0)*kernel (1,4) (3,-4)*(((amp 2 * z 2))*((amp 3 * z 3))*(conj (amp 6 * z 6))).re)+(energy (-4,-4)*kernel (1,4) (3,0)*(((amp 2 * z 2))*((amp 4 * z 4))*0).re)+(energy (-4,-8)*kernel (1,4) (3,4)*(((amp 2 * z 2))*((amp 5 * z 5))*0).re)+(energy (-5,-4)*kernel (1,4) (4,0)*(((amp 2 * z 2))*((amp 6 * z 6))*0).re)+(energy (-3,-4)*kernel (1,4) (2,0)*(((amp 2 * z 2))*((amp 7 * z 7))*(conj (amp 5 * z 5))).re)+(energy (0,-8)*kernel (1,4) (-1,4)*(((amp 2 * z 2))*(conj (amp 0 * z 0))*0).re)+(energy (0,-4)*kernel (1,4) (-1,0)*(((amp 2 * z 2))*(conj (amp 1 * z 1))*0).re)+(energy (0,0)*kernel (1,4) (-1,-4)*(((amp 2 * z 2))*(conj (amp 2 * z 2))*0).re)+(energy (2,-8)*kernel (1,4) (-3,4)*(((amp 2 * z 2))*(conj (amp 3 * z 3))*0).re)+(energy (2,-4)*kernel (1,4) (-3,0)*(((amp 2 * z 2))*(conj (amp 4 * z 4))*0).re)+(energy (2,0)*kernel (1,4) (-3,-4)*(((amp 2 * z 2))*(conj (amp 5 * z 5))*((amp 7 * z 7))).re)+(energy (3,-4)*kernel (1,4) (-4,0)*(((amp 2 * z 2))*(conj (amp 6 * z 6))*((amp 3 * z 3))).re)+(energy (1,-4)*kernel (1,4) (-2,0)*(((amp 2 * z 2))*(conj (amp 7 * z 7))*((amp 0 * z 0))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row3 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((3,-4),q))=
    (energy (-4,0)*kernel (3,-4) (1,4)*(((amp 3 * z 3))*((amp 2 * z 2))*(conj (amp 6 * z 6))).re)+(energy (-2,0)*kernel (3,-4) (-1,4)*(((amp 3 * z 3))*(conj (amp 0 * z 0))*(conj (amp 7 * z 7))).re)+(energy (1,4)*kernel (3,-4) (-4,0)*(((amp 3 * z 3))*(conj (amp 6 * z 6))*((amp 2 * z 2))).re)+(energy (-1,4)*kernel (3,-4) (-2,0)*(((amp 3 * z 3))*(conj (amp 7 * z 7))*(conj (amp 0 * z 0))).re) := by
  rw [expand]
  change (energy (-4,8)*kernel (3,-4) (1,-4)*(((amp 3 * z 3))*((amp 0 * z 0))*0).re)+(energy (-4,4)*kernel (3,-4) (1,0)*(((amp 3 * z 3))*((amp 1 * z 1))*0).re)+(energy (-4,0)*kernel (3,-4) (1,4)*(((amp 3 * z 3))*((amp 2 * z 2))*(conj (amp 6 * z 6))).re)+(energy (-6,8)*kernel (3,-4) (3,-4)*(((amp 3 * z 3))*((amp 3 * z 3))*0).re)+(energy (-6,4)*kernel (3,-4) (3,0)*(((amp 3 * z 3))*((amp 4 * z 4))*0).re)+(energy (-6,0)*kernel (3,-4) (3,4)*(((amp 3 * z 3))*((amp 5 * z 5))*0).re)+(energy (-7,4)*kernel (3,-4) (4,0)*(((amp 3 * z 3))*((amp 6 * z 6))*0).re)+(energy (-5,4)*kernel (3,-4) (2,0)*(((amp 3 * z 3))*((amp 7 * z 7))*0).re)+(energy (-2,0)*kernel (3,-4) (-1,4)*(((amp 3 * z 3))*(conj (amp 0 * z 0))*(conj (amp 7 * z 7))).re)+(energy (-2,4)*kernel (3,-4) (-1,0)*(((amp 3 * z 3))*(conj (amp 1 * z 1))*0).re)+(energy (-2,8)*kernel (3,-4) (-1,-4)*(((amp 3 * z 3))*(conj (amp 2 * z 2))*0).re)+(energy (0,0)*kernel (3,-4) (-3,4)*(((amp 3 * z 3))*(conj (amp 3 * z 3))*0).re)+(energy (0,4)*kernel (3,-4) (-3,0)*(((amp 3 * z 3))*(conj (amp 4 * z 4))*0).re)+(energy (0,8)*kernel (3,-4) (-3,-4)*(((amp 3 * z 3))*(conj (amp 5 * z 5))*0).re)+(energy (1,4)*kernel (3,-4) (-4,0)*(((amp 3 * z 3))*(conj (amp 6 * z 6))*((amp 2 * z 2))).re)+(energy (-1,4)*kernel (3,-4) (-2,0)*(((amp 3 * z 3))*(conj (amp 7 * z 7))*(conj (amp 0 * z 0))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row4 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((3,0),q))=
    0 := by
  rw [expand]
  change (energy (-4,4)*kernel (3,0) (1,-4)*(((amp 4 * z 4))*((amp 0 * z 0))*0).re)+(energy (-4,0)*kernel (3,0) (1,0)*(((amp 4 * z 4))*((amp 1 * z 1))*(conj (amp 6 * z 6))).re)+(energy (-4,-4)*kernel (3,0) (1,4)*(((amp 4 * z 4))*((amp 2 * z 2))*0).re)+(energy (-6,4)*kernel (3,0) (3,-4)*(((amp 4 * z 4))*((amp 3 * z 3))*0).re)+(energy (-6,0)*kernel (3,0) (3,0)*(((amp 4 * z 4))*((amp 4 * z 4))*0).re)+(energy (-6,-4)*kernel (3,0) (3,4)*(((amp 4 * z 4))*((amp 5 * z 5))*0).re)+(energy (-7,0)*kernel (3,0) (4,0)*(((amp 4 * z 4))*((amp 6 * z 6))*0).re)+(energy (-5,0)*kernel (3,0) (2,0)*(((amp 4 * z 4))*((amp 7 * z 7))*0).re)+(energy (-2,-4)*kernel (3,0) (-1,4)*(((amp 4 * z 4))*(conj (amp 0 * z 0))*0).re)+(energy (-2,0)*kernel (3,0) (-1,0)*(((amp 4 * z 4))*(conj (amp 1 * z 1))*(conj (amp 7 * z 7))).re)+(energy (-2,4)*kernel (3,0) (-1,-4)*(((amp 4 * z 4))*(conj (amp 2 * z 2))*0).re)+(energy (0,-4)*kernel (3,0) (-3,4)*(((amp 4 * z 4))*(conj (amp 3 * z 3))*0).re)+(energy (0,0)*kernel (3,0) (-3,0)*(((amp 4 * z 4))*(conj (amp 4 * z 4))*0).re)+(energy (0,4)*kernel (3,0) (-3,-4)*(((amp 4 * z 4))*(conj (amp 5 * z 5))*0).re)+(energy (1,0)*kernel (3,0) (-4,0)*(((amp 4 * z 4))*(conj (amp 6 * z 6))*((amp 1 * z 1))).re)+(energy (-1,0)*kernel (3,0) (-2,0)*(((amp 4 * z 4))*(conj (amp 7 * z 7))*(conj (amp 1 * z 1))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row5 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((3,4),q))=
    (energy (-4,0)*kernel (3,4) (1,-4)*(((amp 5 * z 5))*((amp 0 * z 0))*(conj (amp 6 * z 6))).re)+(energy (-2,0)*kernel (3,4) (-1,-4)*(((amp 5 * z 5))*(conj (amp 2 * z 2))*(conj (amp 7 * z 7))).re)+(energy (1,-4)*kernel (3,4) (-4,0)*(((amp 5 * z 5))*(conj (amp 6 * z 6))*((amp 0 * z 0))).re)+(energy (-1,-4)*kernel (3,4) (-2,0)*(((amp 5 * z 5))*(conj (amp 7 * z 7))*(conj (amp 2 * z 2))).re) := by
  rw [expand]
  change (energy (-4,0)*kernel (3,4) (1,-4)*(((amp 5 * z 5))*((amp 0 * z 0))*(conj (amp 6 * z 6))).re)+(energy (-4,-4)*kernel (3,4) (1,0)*(((amp 5 * z 5))*((amp 1 * z 1))*0).re)+(energy (-4,-8)*kernel (3,4) (1,4)*(((amp 5 * z 5))*((amp 2 * z 2))*0).re)+(energy (-6,0)*kernel (3,4) (3,-4)*(((amp 5 * z 5))*((amp 3 * z 3))*0).re)+(energy (-6,-4)*kernel (3,4) (3,0)*(((amp 5 * z 5))*((amp 4 * z 4))*0).re)+(energy (-6,-8)*kernel (3,4) (3,4)*(((amp 5 * z 5))*((amp 5 * z 5))*0).re)+(energy (-7,-4)*kernel (3,4) (4,0)*(((amp 5 * z 5))*((amp 6 * z 6))*0).re)+(energy (-5,-4)*kernel (3,4) (2,0)*(((amp 5 * z 5))*((amp 7 * z 7))*0).re)+(energy (-2,-8)*kernel (3,4) (-1,4)*(((amp 5 * z 5))*(conj (amp 0 * z 0))*0).re)+(energy (-2,-4)*kernel (3,4) (-1,0)*(((amp 5 * z 5))*(conj (amp 1 * z 1))*0).re)+(energy (-2,0)*kernel (3,4) (-1,-4)*(((amp 5 * z 5))*(conj (amp 2 * z 2))*(conj (amp 7 * z 7))).re)+(energy (0,-8)*kernel (3,4) (-3,4)*(((amp 5 * z 5))*(conj (amp 3 * z 3))*0).re)+(energy (0,-4)*kernel (3,4) (-3,0)*(((amp 5 * z 5))*(conj (amp 4 * z 4))*0).re)+(energy (0,0)*kernel (3,4) (-3,-4)*(((amp 5 * z 5))*(conj (amp 5 * z 5))*0).re)+(energy (1,-4)*kernel (3,4) (-4,0)*(((amp 5 * z 5))*(conj (amp 6 * z 6))*((amp 0 * z 0))).re)+(energy (-1,-4)*kernel (3,4) (-2,0)*(((amp 5 * z 5))*(conj (amp 7 * z 7))*(conj (amp 2 * z 2))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row6 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((4,0),q))=
    (energy (-3,-4)*kernel (4,0) (-1,4)*(((amp 6 * z 6))*(conj (amp 0 * z 0))*(conj (amp 5 * z 5))).re)+(energy (-3,4)*kernel (4,0) (-1,-4)*(((amp 6 * z 6))*(conj (amp 2 * z 2))*(conj (amp 3 * z 3))).re)+(energy (-1,-4)*kernel (4,0) (-3,4)*(((amp 6 * z 6))*(conj (amp 3 * z 3))*(conj (amp 2 * z 2))).re)+(energy (-1,4)*kernel (4,0) (-3,-4)*(((amp 6 * z 6))*(conj (amp 5 * z 5))*(conj (amp 0 * z 0))).re) := by
  rw [expand]
  change (energy (-5,4)*kernel (4,0) (1,-4)*(((amp 6 * z 6))*((amp 0 * z 0))*0).re)+(energy (-5,0)*kernel (4,0) (1,0)*(((amp 6 * z 6))*((amp 1 * z 1))*0).re)+(energy (-5,-4)*kernel (4,0) (1,4)*(((amp 6 * z 6))*((amp 2 * z 2))*0).re)+(energy (-7,4)*kernel (4,0) (3,-4)*(((amp 6 * z 6))*((amp 3 * z 3))*0).re)+(energy (-7,0)*kernel (4,0) (3,0)*(((amp 6 * z 6))*((amp 4 * z 4))*0).re)+(energy (-7,-4)*kernel (4,0) (3,4)*(((amp 6 * z 6))*((amp 5 * z 5))*0).re)+(energy (-8,0)*kernel (4,0) (4,0)*(((amp 6 * z 6))*((amp 6 * z 6))*0).re)+(energy (-6,0)*kernel (4,0) (2,0)*(((amp 6 * z 6))*((amp 7 * z 7))*0).re)+(energy (-3,-4)*kernel (4,0) (-1,4)*(((amp 6 * z 6))*(conj (amp 0 * z 0))*(conj (amp 5 * z 5))).re)+(energy (-3,0)*kernel (4,0) (-1,0)*(((amp 6 * z 6))*(conj (amp 1 * z 1))*(conj (amp 4 * z 4))).re)+(energy (-3,4)*kernel (4,0) (-1,-4)*(((amp 6 * z 6))*(conj (amp 2 * z 2))*(conj (amp 3 * z 3))).re)+(energy (-1,-4)*kernel (4,0) (-3,4)*(((amp 6 * z 6))*(conj (amp 3 * z 3))*(conj (amp 2 * z 2))).re)+(energy (-1,0)*kernel (4,0) (-3,0)*(((amp 6 * z 6))*(conj (amp 4 * z 4))*(conj (amp 1 * z 1))).re)+(energy (-1,4)*kernel (4,0) (-3,-4)*(((amp 6 * z 6))*(conj (amp 5 * z 5))*(conj (amp 0 * z 0))).re)+(energy (0,0)*kernel (4,0) (-4,0)*(((amp 6 * z 6))*(conj (amp 6 * z 6))*0).re)+(energy (-2,0)*kernel (4,0) (-2,0)*(((amp 6 * z 6))*(conj (amp 7 * z 7))*(conj (amp 7 * z 7))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row7 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((2,0),q))=
    (energy (-3,4)*kernel (2,0) (1,-4)*(((amp 7 * z 7))*((amp 0 * z 0))*(conj (amp 3 * z 3))).re)+(energy (-3,-4)*kernel (2,0) (1,4)*(((amp 7 * z 7))*((amp 2 * z 2))*(conj (amp 5 * z 5))).re)+(energy (-1,-4)*kernel (2,0) (-1,4)*(((amp 7 * z 7))*(conj (amp 0 * z 0))*(conj (amp 2 * z 2))).re)+(energy (-1,4)*kernel (2,0) (-1,-4)*(((amp 7 * z 7))*(conj (amp 2 * z 2))*(conj (amp 0 * z 0))).re)+(energy (1,-4)*kernel (2,0) (-3,4)*(((amp 7 * z 7))*(conj (amp 3 * z 3))*((amp 0 * z 0))).re)+(energy (1,4)*kernel (2,0) (-3,-4)*(((amp 7 * z 7))*(conj (amp 5 * z 5))*((amp 2 * z 2))).re) := by
  rw [expand]
  change (energy (-3,4)*kernel (2,0) (1,-4)*(((amp 7 * z 7))*((amp 0 * z 0))*(conj (amp 3 * z 3))).re)+(energy (-3,0)*kernel (2,0) (1,0)*(((amp 7 * z 7))*((amp 1 * z 1))*(conj (amp 4 * z 4))).re)+(energy (-3,-4)*kernel (2,0) (1,4)*(((amp 7 * z 7))*((amp 2 * z 2))*(conj (amp 5 * z 5))).re)+(energy (-5,4)*kernel (2,0) (3,-4)*(((amp 7 * z 7))*((amp 3 * z 3))*0).re)+(energy (-5,0)*kernel (2,0) (3,0)*(((amp 7 * z 7))*((amp 4 * z 4))*0).re)+(energy (-5,-4)*kernel (2,0) (3,4)*(((amp 7 * z 7))*((amp 5 * z 5))*0).re)+(energy (-6,0)*kernel (2,0) (4,0)*(((amp 7 * z 7))*((amp 6 * z 6))*0).re)+(energy (-4,0)*kernel (2,0) (2,0)*(((amp 7 * z 7))*((amp 7 * z 7))*(conj (amp 6 * z 6))).re)+(energy (-1,-4)*kernel (2,0) (-1,4)*(((amp 7 * z 7))*(conj (amp 0 * z 0))*(conj (amp 2 * z 2))).re)+(energy (-1,0)*kernel (2,0) (-1,0)*(((amp 7 * z 7))*(conj (amp 1 * z 1))*(conj (amp 1 * z 1))).re)+(energy (-1,4)*kernel (2,0) (-1,-4)*(((amp 7 * z 7))*(conj (amp 2 * z 2))*(conj (amp 0 * z 0))).re)+(energy (1,-4)*kernel (2,0) (-3,4)*(((amp 7 * z 7))*(conj (amp 3 * z 3))*((amp 0 * z 0))).re)+(energy (1,0)*kernel (2,0) (-3,0)*(((amp 7 * z 7))*(conj (amp 4 * z 4))*((amp 1 * z 1))).re)+(energy (1,4)*kernel (2,0) (-3,-4)*(((amp 7 * z 7))*(conj (amp 5 * z 5))*((amp 2 * z 2))).re)+(energy (2,0)*kernel (2,0) (-4,0)*(((amp 7 * z 7))*(conj (amp 6 * z 6))*((amp 7 * z 7))).re)+(energy (0,0)*kernel (2,0) (-2,0)*(((amp 7 * z 7))*(conj (amp 7 * z 7))*0).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row8 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((-1,4),q))=
    (energy (-2,0)*kernel (-1,4) (3,-4)*((conj (amp 0 * z 0))*((amp 3 * z 3))*(conj (amp 7 * z 7))).re)+(energy (-3,-4)*kernel (-1,4) (4,0)*((conj (amp 0 * z 0))*((amp 6 * z 6))*(conj (amp 5 * z 5))).re)+(energy (-1,-4)*kernel (-1,4) (2,0)*((conj (amp 0 * z 0))*((amp 7 * z 7))*(conj (amp 2 * z 2))).re)+(energy (2,0)*kernel (-1,4) (-1,-4)*((conj (amp 0 * z 0))*(conj (amp 2 * z 2))*((amp 7 * z 7))).re)+(energy (4,0)*kernel (-1,4) (-3,-4)*((conj (amp 0 * z 0))*(conj (amp 5 * z 5))*((amp 6 * z 6))).re)+(energy (3,-4)*kernel (-1,4) (-2,0)*((conj (amp 0 * z 0))*(conj (amp 7 * z 7))*((amp 3 * z 3))).re) := by
  rw [expand]
  change (energy (0,0)*kernel (-1,4) (1,-4)*((conj (amp 0 * z 0))*((amp 0 * z 0))*0).re)+(energy (0,-4)*kernel (-1,4) (1,0)*((conj (amp 0 * z 0))*((amp 1 * z 1))*0).re)+(energy (0,-8)*kernel (-1,4) (1,4)*((conj (amp 0 * z 0))*((amp 2 * z 2))*0).re)+(energy (-2,0)*kernel (-1,4) (3,-4)*((conj (amp 0 * z 0))*((amp 3 * z 3))*(conj (amp 7 * z 7))).re)+(energy (-2,-4)*kernel (-1,4) (3,0)*((conj (amp 0 * z 0))*((amp 4 * z 4))*0).re)+(energy (-2,-8)*kernel (-1,4) (3,4)*((conj (amp 0 * z 0))*((amp 5 * z 5))*0).re)+(energy (-3,-4)*kernel (-1,4) (4,0)*((conj (amp 0 * z 0))*((amp 6 * z 6))*(conj (amp 5 * z 5))).re)+(energy (-1,-4)*kernel (-1,4) (2,0)*((conj (amp 0 * z 0))*((amp 7 * z 7))*(conj (amp 2 * z 2))).re)+(energy (2,-8)*kernel (-1,4) (-1,4)*((conj (amp 0 * z 0))*(conj (amp 0 * z 0))*0).re)+(energy (2,-4)*kernel (-1,4) (-1,0)*((conj (amp 0 * z 0))*(conj (amp 1 * z 1))*0).re)+(energy (2,0)*kernel (-1,4) (-1,-4)*((conj (amp 0 * z 0))*(conj (amp 2 * z 2))*((amp 7 * z 7))).re)+(energy (4,-8)*kernel (-1,4) (-3,4)*((conj (amp 0 * z 0))*(conj (amp 3 * z 3))*0).re)+(energy (4,-4)*kernel (-1,4) (-3,0)*((conj (amp 0 * z 0))*(conj (amp 4 * z 4))*0).re)+(energy (4,0)*kernel (-1,4) (-3,-4)*((conj (amp 0 * z 0))*(conj (amp 5 * z 5))*((amp 6 * z 6))).re)+(energy (5,-4)*kernel (-1,4) (-4,0)*((conj (amp 0 * z 0))*(conj (amp 6 * z 6))*0).re)+(energy (3,-4)*kernel (-1,4) (-2,0)*((conj (amp 0 * z 0))*(conj (amp 7 * z 7))*((amp 3 * z 3))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row9 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((-1,0),q))=
    0 := by
  rw [expand]
  change (energy (0,4)*kernel (-1,0) (1,-4)*((conj (amp 1 * z 1))*((amp 0 * z 0))*0).re)+(energy (0,0)*kernel (-1,0) (1,0)*((conj (amp 1 * z 1))*((amp 1 * z 1))*0).re)+(energy (0,-4)*kernel (-1,0) (1,4)*((conj (amp 1 * z 1))*((amp 2 * z 2))*0).re)+(energy (-2,4)*kernel (-1,0) (3,-4)*((conj (amp 1 * z 1))*((amp 3 * z 3))*0).re)+(energy (-2,0)*kernel (-1,0) (3,0)*((conj (amp 1 * z 1))*((amp 4 * z 4))*(conj (amp 7 * z 7))).re)+(energy (-2,-4)*kernel (-1,0) (3,4)*((conj (amp 1 * z 1))*((amp 5 * z 5))*0).re)+(energy (-3,0)*kernel (-1,0) (4,0)*((conj (amp 1 * z 1))*((amp 6 * z 6))*(conj (amp 4 * z 4))).re)+(energy (-1,0)*kernel (-1,0) (2,0)*((conj (amp 1 * z 1))*((amp 7 * z 7))*(conj (amp 1 * z 1))).re)+(energy (2,-4)*kernel (-1,0) (-1,4)*((conj (amp 1 * z 1))*(conj (amp 0 * z 0))*0).re)+(energy (2,0)*kernel (-1,0) (-1,0)*((conj (amp 1 * z 1))*(conj (amp 1 * z 1))*((amp 7 * z 7))).re)+(energy (2,4)*kernel (-1,0) (-1,-4)*((conj (amp 1 * z 1))*(conj (amp 2 * z 2))*0).re)+(energy (4,-4)*kernel (-1,0) (-3,4)*((conj (amp 1 * z 1))*(conj (amp 3 * z 3))*0).re)+(energy (4,0)*kernel (-1,0) (-3,0)*((conj (amp 1 * z 1))*(conj (amp 4 * z 4))*((amp 6 * z 6))).re)+(energy (4,4)*kernel (-1,0) (-3,-4)*((conj (amp 1 * z 1))*(conj (amp 5 * z 5))*0).re)+(energy (5,0)*kernel (-1,0) (-4,0)*((conj (amp 1 * z 1))*(conj (amp 6 * z 6))*0).re)+(energy (3,0)*kernel (-1,0) (-2,0)*((conj (amp 1 * z 1))*(conj (amp 7 * z 7))*((amp 4 * z 4))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row10 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((-1,-4),q))=
    (energy (-2,0)*kernel (-1,-4) (3,4)*((conj (amp 2 * z 2))*((amp 5 * z 5))*(conj (amp 7 * z 7))).re)+(energy (-3,4)*kernel (-1,-4) (4,0)*((conj (amp 2 * z 2))*((amp 6 * z 6))*(conj (amp 3 * z 3))).re)+(energy (-1,4)*kernel (-1,-4) (2,0)*((conj (amp 2 * z 2))*((amp 7 * z 7))*(conj (amp 0 * z 0))).re)+(energy (2,0)*kernel (-1,-4) (-1,4)*((conj (amp 2 * z 2))*(conj (amp 0 * z 0))*((amp 7 * z 7))).re)+(energy (4,0)*kernel (-1,-4) (-3,4)*((conj (amp 2 * z 2))*(conj (amp 3 * z 3))*((amp 6 * z 6))).re)+(energy (3,4)*kernel (-1,-4) (-2,0)*((conj (amp 2 * z 2))*(conj (amp 7 * z 7))*((amp 5 * z 5))).re) := by
  rw [expand]
  change (energy (0,8)*kernel (-1,-4) (1,-4)*((conj (amp 2 * z 2))*((amp 0 * z 0))*0).re)+(energy (0,4)*kernel (-1,-4) (1,0)*((conj (amp 2 * z 2))*((amp 1 * z 1))*0).re)+(energy (0,0)*kernel (-1,-4) (1,4)*((conj (amp 2 * z 2))*((amp 2 * z 2))*0).re)+(energy (-2,8)*kernel (-1,-4) (3,-4)*((conj (amp 2 * z 2))*((amp 3 * z 3))*0).re)+(energy (-2,4)*kernel (-1,-4) (3,0)*((conj (amp 2 * z 2))*((amp 4 * z 4))*0).re)+(energy (-2,0)*kernel (-1,-4) (3,4)*((conj (amp 2 * z 2))*((amp 5 * z 5))*(conj (amp 7 * z 7))).re)+(energy (-3,4)*kernel (-1,-4) (4,0)*((conj (amp 2 * z 2))*((amp 6 * z 6))*(conj (amp 3 * z 3))).re)+(energy (-1,4)*kernel (-1,-4) (2,0)*((conj (amp 2 * z 2))*((amp 7 * z 7))*(conj (amp 0 * z 0))).re)+(energy (2,0)*kernel (-1,-4) (-1,4)*((conj (amp 2 * z 2))*(conj (amp 0 * z 0))*((amp 7 * z 7))).re)+(energy (2,4)*kernel (-1,-4) (-1,0)*((conj (amp 2 * z 2))*(conj (amp 1 * z 1))*0).re)+(energy (2,8)*kernel (-1,-4) (-1,-4)*((conj (amp 2 * z 2))*(conj (amp 2 * z 2))*0).re)+(energy (4,0)*kernel (-1,-4) (-3,4)*((conj (amp 2 * z 2))*(conj (amp 3 * z 3))*((amp 6 * z 6))).re)+(energy (4,4)*kernel (-1,-4) (-3,0)*((conj (amp 2 * z 2))*(conj (amp 4 * z 4))*0).re)+(energy (4,8)*kernel (-1,-4) (-3,-4)*((conj (amp 2 * z 2))*(conj (amp 5 * z 5))*0).re)+(energy (5,4)*kernel (-1,-4) (-4,0)*((conj (amp 2 * z 2))*(conj (amp 6 * z 6))*0).re)+(energy (3,4)*kernel (-1,-4) (-2,0)*((conj (amp 2 * z 2))*(conj (amp 7 * z 7))*((amp 5 * z 5))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row11 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((-3,4),q))=
    (energy (2,0)*kernel (-3,4) (1,-4)*((conj (amp 3 * z 3))*((amp 0 * z 0))*((amp 7 * z 7))).re)+(energy (-1,-4)*kernel (-3,4) (4,0)*((conj (amp 3 * z 3))*((amp 6 * z 6))*(conj (amp 2 * z 2))).re)+(energy (1,-4)*kernel (-3,4) (2,0)*((conj (amp 3 * z 3))*((amp 7 * z 7))*((amp 0 * z 0))).re)+(energy (4,0)*kernel (-3,4) (-1,-4)*((conj (amp 3 * z 3))*(conj (amp 2 * z 2))*((amp 6 * z 6))).re) := by
  rw [expand]
  change (energy (2,0)*kernel (-3,4) (1,-4)*((conj (amp 3 * z 3))*((amp 0 * z 0))*((amp 7 * z 7))).re)+(energy (2,-4)*kernel (-3,4) (1,0)*((conj (amp 3 * z 3))*((amp 1 * z 1))*0).re)+(energy (2,-8)*kernel (-3,4) (1,4)*((conj (amp 3 * z 3))*((amp 2 * z 2))*0).re)+(energy (0,0)*kernel (-3,4) (3,-4)*((conj (amp 3 * z 3))*((amp 3 * z 3))*0).re)+(energy (0,-4)*kernel (-3,4) (3,0)*((conj (amp 3 * z 3))*((amp 4 * z 4))*0).re)+(energy (0,-8)*kernel (-3,4) (3,4)*((conj (amp 3 * z 3))*((amp 5 * z 5))*0).re)+(energy (-1,-4)*kernel (-3,4) (4,0)*((conj (amp 3 * z 3))*((amp 6 * z 6))*(conj (amp 2 * z 2))).re)+(energy (1,-4)*kernel (-3,4) (2,0)*((conj (amp 3 * z 3))*((amp 7 * z 7))*((amp 0 * z 0))).re)+(energy (4,-8)*kernel (-3,4) (-1,4)*((conj (amp 3 * z 3))*(conj (amp 0 * z 0))*0).re)+(energy (4,-4)*kernel (-3,4) (-1,0)*((conj (amp 3 * z 3))*(conj (amp 1 * z 1))*0).re)+(energy (4,0)*kernel (-3,4) (-1,-4)*((conj (amp 3 * z 3))*(conj (amp 2 * z 2))*((amp 6 * z 6))).re)+(energy (6,-8)*kernel (-3,4) (-3,4)*((conj (amp 3 * z 3))*(conj (amp 3 * z 3))*0).re)+(energy (6,-4)*kernel (-3,4) (-3,0)*((conj (amp 3 * z 3))*(conj (amp 4 * z 4))*0).re)+(energy (6,0)*kernel (-3,4) (-3,-4)*((conj (amp 3 * z 3))*(conj (amp 5 * z 5))*0).re)+(energy (7,-4)*kernel (-3,4) (-4,0)*((conj (amp 3 * z 3))*(conj (amp 6 * z 6))*0).re)+(energy (5,-4)*kernel (-3,4) (-2,0)*((conj (amp 3 * z 3))*(conj (amp 7 * z 7))*0).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row12 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((-3,0),q))=
    0 := by
  rw [expand]
  change (energy (2,4)*kernel (-3,0) (1,-4)*((conj (amp 4 * z 4))*((amp 0 * z 0))*0).re)+(energy (2,0)*kernel (-3,0) (1,0)*((conj (amp 4 * z 4))*((amp 1 * z 1))*((amp 7 * z 7))).re)+(energy (2,-4)*kernel (-3,0) (1,4)*((conj (amp 4 * z 4))*((amp 2 * z 2))*0).re)+(energy (0,4)*kernel (-3,0) (3,-4)*((conj (amp 4 * z 4))*((amp 3 * z 3))*0).re)+(energy (0,0)*kernel (-3,0) (3,0)*((conj (amp 4 * z 4))*((amp 4 * z 4))*0).re)+(energy (0,-4)*kernel (-3,0) (3,4)*((conj (amp 4 * z 4))*((amp 5 * z 5))*0).re)+(energy (-1,0)*kernel (-3,0) (4,0)*((conj (amp 4 * z 4))*((amp 6 * z 6))*(conj (amp 1 * z 1))).re)+(energy (1,0)*kernel (-3,0) (2,0)*((conj (amp 4 * z 4))*((amp 7 * z 7))*((amp 1 * z 1))).re)+(energy (4,-4)*kernel (-3,0) (-1,4)*((conj (amp 4 * z 4))*(conj (amp 0 * z 0))*0).re)+(energy (4,0)*kernel (-3,0) (-1,0)*((conj (amp 4 * z 4))*(conj (amp 1 * z 1))*((amp 6 * z 6))).re)+(energy (4,4)*kernel (-3,0) (-1,-4)*((conj (amp 4 * z 4))*(conj (amp 2 * z 2))*0).re)+(energy (6,-4)*kernel (-3,0) (-3,4)*((conj (amp 4 * z 4))*(conj (amp 3 * z 3))*0).re)+(energy (6,0)*kernel (-3,0) (-3,0)*((conj (amp 4 * z 4))*(conj (amp 4 * z 4))*0).re)+(energy (6,4)*kernel (-3,0) (-3,-4)*((conj (amp 4 * z 4))*(conj (amp 5 * z 5))*0).re)+(energy (7,0)*kernel (-3,0) (-4,0)*((conj (amp 4 * z 4))*(conj (amp 6 * z 6))*0).re)+(energy (5,0)*kernel (-3,0) (-2,0)*((conj (amp 4 * z 4))*(conj (amp 7 * z 7))*0).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row13 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((-3,-4),q))=
    (energy (2,0)*kernel (-3,-4) (1,4)*((conj (amp 5 * z 5))*((amp 2 * z 2))*((amp 7 * z 7))).re)+(energy (-1,4)*kernel (-3,-4) (4,0)*((conj (amp 5 * z 5))*((amp 6 * z 6))*(conj (amp 0 * z 0))).re)+(energy (1,4)*kernel (-3,-4) (2,0)*((conj (amp 5 * z 5))*((amp 7 * z 7))*((amp 2 * z 2))).re)+(energy (4,0)*kernel (-3,-4) (-1,4)*((conj (amp 5 * z 5))*(conj (amp 0 * z 0))*((amp 6 * z 6))).re) := by
  rw [expand]
  change (energy (2,8)*kernel (-3,-4) (1,-4)*((conj (amp 5 * z 5))*((amp 0 * z 0))*0).re)+(energy (2,4)*kernel (-3,-4) (1,0)*((conj (amp 5 * z 5))*((amp 1 * z 1))*0).re)+(energy (2,0)*kernel (-3,-4) (1,4)*((conj (amp 5 * z 5))*((amp 2 * z 2))*((amp 7 * z 7))).re)+(energy (0,8)*kernel (-3,-4) (3,-4)*((conj (amp 5 * z 5))*((amp 3 * z 3))*0).re)+(energy (0,4)*kernel (-3,-4) (3,0)*((conj (amp 5 * z 5))*((amp 4 * z 4))*0).re)+(energy (0,0)*kernel (-3,-4) (3,4)*((conj (amp 5 * z 5))*((amp 5 * z 5))*0).re)+(energy (-1,4)*kernel (-3,-4) (4,0)*((conj (amp 5 * z 5))*((amp 6 * z 6))*(conj (amp 0 * z 0))).re)+(energy (1,4)*kernel (-3,-4) (2,0)*((conj (amp 5 * z 5))*((amp 7 * z 7))*((amp 2 * z 2))).re)+(energy (4,0)*kernel (-3,-4) (-1,4)*((conj (amp 5 * z 5))*(conj (amp 0 * z 0))*((amp 6 * z 6))).re)+(energy (4,4)*kernel (-3,-4) (-1,0)*((conj (amp 5 * z 5))*(conj (amp 1 * z 1))*0).re)+(energy (4,8)*kernel (-3,-4) (-1,-4)*((conj (amp 5 * z 5))*(conj (amp 2 * z 2))*0).re)+(energy (6,0)*kernel (-3,-4) (-3,4)*((conj (amp 5 * z 5))*(conj (amp 3 * z 3))*0).re)+(energy (6,4)*kernel (-3,-4) (-3,0)*((conj (amp 5 * z 5))*(conj (amp 4 * z 4))*0).re)+(energy (6,8)*kernel (-3,-4) (-3,-4)*((conj (amp 5 * z 5))*(conj (amp 5 * z 5))*0).re)+(energy (7,4)*kernel (-3,-4) (-4,0)*((conj (amp 5 * z 5))*(conj (amp 6 * z 6))*0).re)+(energy (5,4)*kernel (-3,-4) (-2,0)*((conj (amp 5 * z 5))*(conj (amp 7 * z 7))*0).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row14 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((-4,0),q))=
    (energy (3,4)*kernel (-4,0) (1,-4)*((conj (amp 6 * z 6))*((amp 0 * z 0))*((amp 5 * z 5))).re)+(energy (3,-4)*kernel (-4,0) (1,4)*((conj (amp 6 * z 6))*((amp 2 * z 2))*((amp 3 * z 3))).re)+(energy (1,4)*kernel (-4,0) (3,-4)*((conj (amp 6 * z 6))*((amp 3 * z 3))*((amp 2 * z 2))).re)+(energy (1,-4)*kernel (-4,0) (3,4)*((conj (amp 6 * z 6))*((amp 5 * z 5))*((amp 0 * z 0))).re) := by
  rw [expand]
  change (energy (3,4)*kernel (-4,0) (1,-4)*((conj (amp 6 * z 6))*((amp 0 * z 0))*((amp 5 * z 5))).re)+(energy (3,0)*kernel (-4,0) (1,0)*((conj (amp 6 * z 6))*((amp 1 * z 1))*((amp 4 * z 4))).re)+(energy (3,-4)*kernel (-4,0) (1,4)*((conj (amp 6 * z 6))*((amp 2 * z 2))*((amp 3 * z 3))).re)+(energy (1,4)*kernel (-4,0) (3,-4)*((conj (amp 6 * z 6))*((amp 3 * z 3))*((amp 2 * z 2))).re)+(energy (1,0)*kernel (-4,0) (3,0)*((conj (amp 6 * z 6))*((amp 4 * z 4))*((amp 1 * z 1))).re)+(energy (1,-4)*kernel (-4,0) (3,4)*((conj (amp 6 * z 6))*((amp 5 * z 5))*((amp 0 * z 0))).re)+(energy (0,0)*kernel (-4,0) (4,0)*((conj (amp 6 * z 6))*((amp 6 * z 6))*0).re)+(energy (2,0)*kernel (-4,0) (2,0)*((conj (amp 6 * z 6))*((amp 7 * z 7))*((amp 7 * z 7))).re)+(energy (5,-4)*kernel (-4,0) (-1,4)*((conj (amp 6 * z 6))*(conj (amp 0 * z 0))*0).re)+(energy (5,0)*kernel (-4,0) (-1,0)*((conj (amp 6 * z 6))*(conj (amp 1 * z 1))*0).re)+(energy (5,4)*kernel (-4,0) (-1,-4)*((conj (amp 6 * z 6))*(conj (amp 2 * z 2))*0).re)+(energy (7,-4)*kernel (-4,0) (-3,4)*((conj (amp 6 * z 6))*(conj (amp 3 * z 3))*0).re)+(energy (7,0)*kernel (-4,0) (-3,0)*((conj (amp 6 * z 6))*(conj (amp 4 * z 4))*0).re)+(energy (7,4)*kernel (-4,0) (-3,-4)*((conj (amp 6 * z 6))*(conj (amp 5 * z 5))*0).re)+(energy (8,0)*kernel (-4,0) (-4,0)*((conj (amp 6 * z 6))*(conj (amp 6 * z 6))*0).re)+(energy (6,0)*kernel (-4,0) (-2,0)*((conj (amp 6 * z 6))*(conj (amp 7 * z 7))*0).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
theorem row15 (z : Ang) : (∑ q ∈ hit, NS.tri energy (fld z) (fld z) (fld z) ((-2,0),q))=
    (energy (1,4)*kernel (-2,0) (1,-4)*((conj (amp 7 * z 7))*((amp 0 * z 0))*((amp 2 * z 2))).re)+(energy (1,-4)*kernel (-2,0) (1,4)*((conj (amp 7 * z 7))*((amp 2 * z 2))*((amp 0 * z 0))).re)+(energy (-1,4)*kernel (-2,0) (3,-4)*((conj (amp 7 * z 7))*((amp 3 * z 3))*(conj (amp 0 * z 0))).re)+(energy (-1,-4)*kernel (-2,0) (3,4)*((conj (amp 7 * z 7))*((amp 5 * z 5))*(conj (amp 2 * z 2))).re)+(energy (3,-4)*kernel (-2,0) (-1,4)*((conj (amp 7 * z 7))*(conj (amp 0 * z 0))*((amp 3 * z 3))).re)+(energy (3,4)*kernel (-2,0) (-1,-4)*((conj (amp 7 * z 7))*(conj (amp 2 * z 2))*((amp 5 * z 5))).re) := by
  rw [expand]
  change (energy (1,4)*kernel (-2,0) (1,-4)*((conj (amp 7 * z 7))*((amp 0 * z 0))*((amp 2 * z 2))).re)+(energy (1,0)*kernel (-2,0) (1,0)*((conj (amp 7 * z 7))*((amp 1 * z 1))*((amp 1 * z 1))).re)+(energy (1,-4)*kernel (-2,0) (1,4)*((conj (amp 7 * z 7))*((amp 2 * z 2))*((amp 0 * z 0))).re)+(energy (-1,4)*kernel (-2,0) (3,-4)*((conj (amp 7 * z 7))*((amp 3 * z 3))*(conj (amp 0 * z 0))).re)+(energy (-1,0)*kernel (-2,0) (3,0)*((conj (amp 7 * z 7))*((amp 4 * z 4))*(conj (amp 1 * z 1))).re)+(energy (-1,-4)*kernel (-2,0) (3,4)*((conj (amp 7 * z 7))*((amp 5 * z 5))*(conj (amp 2 * z 2))).re)+(energy (-2,0)*kernel (-2,0) (4,0)*((conj (amp 7 * z 7))*((amp 6 * z 6))*(conj (amp 7 * z 7))).re)+(energy (0,0)*kernel (-2,0) (2,0)*((conj (amp 7 * z 7))*((amp 7 * z 7))*0).re)+(energy (3,-4)*kernel (-2,0) (-1,4)*((conj (amp 7 * z 7))*(conj (amp 0 * z 0))*((amp 3 * z 3))).re)+(energy (3,0)*kernel (-2,0) (-1,0)*((conj (amp 7 * z 7))*(conj (amp 1 * z 1))*((amp 4 * z 4))).re)+(energy (3,4)*kernel (-2,0) (-1,-4)*((conj (amp 7 * z 7))*(conj (amp 2 * z 2))*((amp 5 * z 5))).re)+(energy (5,-4)*kernel (-2,0) (-3,4)*((conj (amp 7 * z 7))*(conj (amp 3 * z 3))*0).re)+(energy (5,0)*kernel (-2,0) (-3,0)*((conj (amp 7 * z 7))*(conj (amp 4 * z 4))*0).re)+(energy (5,4)*kernel (-2,0) (-3,-4)*((conj (amp 7 * z 7))*(conj (amp 5 * z 5))*0).re)+(energy (6,0)*kernel (-2,0) (-4,0)*((conj (amp 7 * z 7))*(conj (amp 6 * z 6))*0).re)+(energy (4,0)*kernel (-2,0) (-2,0)*((conj (amp 7 * z 7))*(conj (amp 7 * z 7))*((amp 6 * z 6))).re) = _
  simp only [mul_zero,Complex.zero_re,add_zero,zero_add]
  <;> norm_num [kernel,det,energy] <;> ring
def obs (z : Ang) := (z 2*conj (z 1)).im+(z 1*conj (z 0)).im-
   (z 5*conj (z 4)).im-(z 4*conj (z 3)).im
def res (z : Ang) := (z 2*z 3*conj (z 6)).im-(z 0*z 5*conj (z 6)).im-
    (z 2*z 7*conj (z 5)).im+(z 0*z 7*conj (z 3)).im
theorem H (z : Ang) : (adv (fld z) F4).re=obs z := by
  rw [adv,tsum_eq_sum (s:=hit) _,expand]
  · change (((kernel (1,-4) (-1,8):ℂ)*(((amp 0 * z 0))*0))+((kernel (1,0) (-1,4):ℂ)*(((amp 1 * z 1))*(conj (amp 0 * z 0))))+((kernel (1,4) (-1,0):ℂ)*(((amp 2 * z 2))*(conj (amp 1 * z 1))))+((kernel (3,-4) (-3,8):ℂ)*(((amp 3 * z 3))*0))+((kernel (3,0) (-3,4):ℂ)*(((amp 4 * z 4))*(conj (amp 3 * z 3))))+((kernel (3,4) (-3,0):ℂ)*(((amp 5 * z 5))*(conj (amp 4 * z 4))))+((kernel (4,0) (-4,4):ℂ)*(((amp 6 * z 6))*0))+((kernel (2,0) (-2,4):ℂ)*(((amp 7 * z 7))*0))+((kernel (-1,4) (1,0):ℂ)*((conj (amp 0 * z 0))*((amp 1 * z 1))))+((kernel (-1,0) (1,4):ℂ)*((conj (amp 1 * z 1))*((amp 2 * z 2))))+((kernel (-1,-4) (1,8):ℂ)*((conj (amp 2 * z 2))*0))+((kernel (-3,4) (3,0):ℂ)*((conj (amp 3 * z 3))*((amp 4 * z 4))))+((kernel (-3,0) (3,4):ℂ)*((conj (amp 4 * z 4))*((amp 5 * z 5))))+((kernel (-3,-4) (3,8):ℂ)*((conj (amp 5 * z 5))*0))+((kernel (-4,0) (4,4):ℂ)*((conj (amp 6 * z 6))*0))+((kernel (-2,0) (2,4):ℂ)*((conj (amp 7 * z 7))*0))).re = _
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re]
    norm_num [kernel,det,energy,obs,amp,Complex.mul_re,Complex.mul_im] <;> ring
  intro p hp
  simp [NS.term,out hp]
theorem R (z : Ang) : rawT (fld z)=res z := by
  change (∑' a, NS.tri energy (fld z) (fld z) (fld z) a)=_
  rw [tsum_eq_sum (s:=hit ×ˢ hit) _,Finset.sum_product,expand]
  · rw [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re]
    norm_num [kernel,det,energy,res,amp,Complex.mul_re,Complex.mul_im] <;> ring
  intro p hp
  simp only [Finset.mem_product,not_and] at hp
  by_cases a : p.1 ∈ hit
  · simp [NS.tri,out (hp a)]
  simp [NS.tri,out a]
end Quint
end

-- Source module QuintBounds
noncomputable section
namespace Quint
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {a b c d : ℂ} {s : ℝ}
def close (s : ℝ) (a : ℂ) := ‖a‖=1 ∧ ‖a-1‖≤s
theorem close.bar (h : close s a) : close s (conj a) := by
  unfold close;rw [Complex.norm_conj,show conj a-1=conj (a-1) by simp,Complex.norm_conj];exact h
theorem close.mul {r : ℝ} (h : close s a) (j : close r b) : close (s+r) (a*b) := by
  refine ⟨by rw [norm_mul,h.1,j.1,mul_one],?_⟩
  rw [show a*b-1=(a-1)*b+(b-1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ j.2)
  rw [norm_mul,j.1,mul_one];exact h.2
theorem close.relax {r : ℝ} (h : close s a) (e : s≤r) : close r a := ⟨h.1,h.2.trans e⟩
theorem close.im (h : close s a) : |a.im|≤s := by
  simpa using (Complex.abs_im_le_norm (a-1)).trans h.2
theorem close.re (h : close s a) : |a.re-1|≤s^2 := by
  have P := h.1
  have U : ‖a‖^2=(1:ℝ) := by rw [P];norm_num
  have V := pow_le_pow_left₀ (norm_nonneg _) h.2 2
  rw [Complex.sq_norm,Complex.normSq_apply] at U V
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at V
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg s],by nlinarith [sq_nonneg s,sq_nonneg (a.re-1),sq_nonneg a.im]⟩
theorem close.error (h : close s a) (j : close s b) : |(a*b).im-a.im-b.im| ≤ 2*s^3 := by
  rw [show (a*b).im-a.im-b.im=(a.re-1)*b.im+a.im*(b.re-1) by rw [Complex.mul_im];ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,show 2*s^3=s^2*s+s*s^2 by ring]
  exact add_le_add (mul_le_mul h.re j.im (abs_nonneg _) (sq_nonneg _))
    (mul_le_mul h.im j.re (abs_nonneg _) ((abs_nonneg _).trans h.im))
theorem fourIm (ha : close s a) (hb : close s b) (hc : close s c) (hd : close s d)
    (e : a.im+b.im-c.im-d.im=0) :
    |(a*b*conj (c*d)).im|≤20*s^3 := by
  have A := abs_le.mp (ha.error hb)
  have B := abs_le.mp (hc.error hd)
  have C := abs_le.mp ((ha.mul hb).error (hc.mul hd).bar)
  rw [Complex.conj_im] at C
  apply abs_le.mpr
  constructor <;> linarith
theorem rbound (u : ‖a‖=1) (p : 0 ≤ a.re) (g : |a.im| ≤ 20*s^3) :
    |a.re-1| ≤ 400*s^6 := by
  have q : ‖a‖^2=(1:ℝ) := by rw [u];norm_num
  rw [Complex.sq_norm,Complex.normSq_apply] at q
  have e := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at e
  have t : a.re ≤ 1 := by nlinarith [sq_nonneg a.im]
  rw [abs_of_nonpos (sub_nonpos.mpr t)]
  nlinarith [mul_nonneg p (sub_nonneg.mpr t)]
theorem resultBound (u : ‖a‖=1) (p : 0≤a.re) (g : |a.im| ≤ 20*s^3)
    (hb : close (3*s) b) (hc : close (3*s) c) (l : s≤1) :
    |((a-1)*(b-c)).im|≤2760*s^5 := by
  have z : 0≤s := by linarith [(norm_nonneg _).trans hb.2]
  have low : |b.im-c.im|≤6*s := by
    exact (abs_sub _ _).trans ((add_le_add hb.im hc.im).trans (by linarith))
  have top : |b.re-c.re|≤18*s^2 := by
    rw [show b.re-c.re=b.re-1-(c.re-1) by ring]
    exact (abs_sub _ _).trans ((add_le_add hb.re hc.re).trans (by linarith))
  simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (rbound u p g) low (abs_nonneg _) (by positivity))
      (mul_le_mul g top (abs_nonneg _) (by positivity))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (show s^2≤1 by nlinarith) (pow_nonneg z 5)]
end Quint
end

-- Source module UpperFive
noncomputable section
namespace Quint
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
def jump (z : Ang) := z 2*z 3*conj (z 0*z 5)
def left (z : Ang) := z 0*z 5*conj (z 6)
def right (z : Ang) := z 0*z 7*conj (z 3)
theorem cancelU {z : Ang} (u : unit z) (i : Fin 8) : z i*conj (z i)=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u i];norm_num
theorem splitR {z : Ang} (u : unit z) :
    res z=((jump z-1)*(left z-right z)).im := by
  have A : jump z * left z=z 2*z 3*conj (z 6) := by
    unfold jump left;rw [map_mul]
    linear_combination z 2*z 3*conj (z 6)*(z 5*conj (z 5))*(cancelU u 0) +
      z 2*z 3*conj (z 6)*(cancelU u 5)
  have B : jump z * right z=z 2*z 7*conj (z 5) := by
    unfold jump right;rw [map_mul]
    linear_combination z 2*z 7*conj (z 5)*(z 3*conj (z 3))*(cancelU u 0) +
      z 2*z 7*conj (z 5)*(cancelU u 3)
  rw [sub_mul,mul_sub,A,B,one_mul,Complex.sub_im,Complex.sub_im,Complex.sub_im]
  unfold res left right;ring
theorem inner {z : Ang} (u : unit z) :
    (z 2*conj (z 1))*(z 1*conj (z 0))*conj ((z 5*conj (z 4))*(z 4*conj (z 3)))=jump z := by
  have e (i j k : Fin 8) : z i*conj (z j)*(z j*conj (z k))=z i*conj (z k) := by
    linear_combination z i*conj (z k)*(cancelU u j)
  rw [e,e,jump,map_mul,map_mul,starRingEnd_self_apply];ring
theorem control {z : Ang} {s : ℝ} (h : ∀ i, close s (z i)) (e : obs z=0) (l : s≤1/4) :
    |res z|≤2760*(2*s)^5 := by
  have u : unit z := fun i => (h i).1
  have g := fourIm ((h 2).mul (h 1).bar) ((h 1).mul (h 0).bar)
    ((h 5).mul (h 4).bar) ((h 4).mul (h 3).bar) e
  rw [inner u,←two_mul] at g
  have A : close (s+s+(s+s)) (jump z) := ((h 2).mul (h 3)).mul ((h 0).mul (h 5)).bar
  have L : close (s+s+s) (left z) := ((h 0).mul (h 5)).mul (h 6).bar
  have D : close (s+s+s) (right z) := ((h 0).mul (h 7)).mul (h 3).bar
  have n : 0≤s := (norm_nonneg _).trans (h 0).2
  have p := (abs_le.mp A.re).1
  rw [splitR u]
  exact resultBound A.1 (by nlinarith) g (L.relax (by linarith)) (D.relax (by linarith)) (by linarith)
theorem estimate (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ d in small, ∀ u : Shell 4 ∅ center,
       Sob m d (u.state-center) → |rawT u.state-rawT center| ≤ C*d^5 := by
  let M := (∑ i : Fin 8, 1/‖amp i‖)+1
  have m0 : 0<M := by unfold M;positivity
  refine ⟨2760*(2*M)^5,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0<(1/4)/M by positivity)] with d hd u hu
  let z := turn u.state
  have closeZ (i : Fin 8) : close (M*d) (z i) := by
    refine ⟨turnUnit u.state u.agrees.1 i,?_⟩
    have B : ‖u.state (site i)-center (site i)‖ ≤ d :=
      (le_mul_of_one_le_right (norm_nonneg _) (w1 m (site i))).trans (hu.le (site i))
    have L : 1/‖amp i‖ ≤ M := by
      unfold M
      exact (Finset.single_le_sum (f:=fun i => 1/‖amp i‖) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans (by linarith)
    have zt : z i-1=(u.state (site i)-center (site i))/amp i := by
      unfold center
      rw [atSite,Pi.one_apply,mul_one,sub_div,div_self (ampNZ i)];rfl
    rw [zt,norm_div,
      show ‖u.state (site i)-center (site i)‖/‖amp i‖=1/‖amp i‖*‖u.state (site i)-center (site i)‖ by ring]
    exact mul_le_mul L B (norm_nonneg _) m0.le
  have r : u.state=fld z := recoverF _ u.init.1 u.agrees.1
  have E : (adv u.state F4).re=(adv center F4).re := u.agrees.2.2.1
  rw [r,center,H,H,show obs 1=0 by simp [obs]] at E
  rw [r,center,R,R,show res 1=0 by simp [res],sub_zero,mul_assoc,←mul_pow,mul_assoc]
  exact control closeZ E (by rw [mul_comm];exact ((lt_div_iff₀ m0).mp hd.2).le)
end Quint
end

-- Source module PathFive
noncomputable section
namespace Quint
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
def co (t : ℝ) := Real.sqrt (1-t^2)
def zeta (t : ℝ) : ℂ := ⟨co t,t⟩
def wave (t : ℝ) : Ang :=
  ![1,1,zeta t^2,conj (zeta (t*co t)),1,zeta (t*co t),zeta t,1]
def walk (t : ℝ) := fld (wave t)
theorem walk0 : walk 0=center := by
  have z : zeta 0=1 := by apply Complex.ext <;> simp [zeta,co]
  suffices wave 0=1 by rw [walk,this,center]
  funext i;fin_cases i <;> simp [wave,z]
variable {t : ℝ}
theorem trig (p : 0≤t) (l : t≤1) : co t^2+t^2=1 ∧ 0≤co t ∧ co t≤1 := by
  have a : co t^2=1-t^2 := Real.sq_sqrt (by nlinarith)
  exact ⟨by linarith,Real.sqrt_nonneg _,by nlinarith⟩
theorem innerSmall (p : 0≤t) (l : t≤1) : 0≤t*co t ∧ t*co t≤1 :=
  ⟨mul_nonneg p (trig p l).2.1,by nlinarith [(trig p l).2.2]⟩
theorem circle (p : 0≤t) (l : t≤1) : ‖zeta t‖=1 := by
  have a : ‖zeta t‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change co t*co t+t*t=1
    nlinarith [(trig p l).1]
  nlinarith [norm_nonneg (zeta t)]
theorem unitWave (p : 0≤t) (l : t≤1) : unit (wave t) := by
  have d := innerSmall p l
  intro i
  fin_cases i <;> simp [wave,circle p l,circle d.1 d.2]
theorem lip (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t in 𝓝 (0:ℝ), Sob m (C*‖t‖) (walk t-walk 0) := by
  let f := walk
  have D : DifferentiableAt ℝ co 0 :=
    ((differentiableAt_const (1:ℝ) (x:=(0:ℝ))).sub (differentiableAt_id.pow 2)).sqrt (by norm_num)
  have G : DifferentiableAt ℝ zeta 0 := by
    have e : zeta = fun t : ℝ => (co t:ℂ)+(t:ℂ)*Complex.I := by
      funext t;apply Complex.ext <;> simp [zeta]
    rw [e]
    exact (Complex.ofRealCLM.differentiableAt.comp _ D).add (Complex.ofRealCLM.differentiableAt.mul_const _)
  have G' : DifferentiableAt ℝ (fun t => zeta (t*co t)) 0 := by
    exact (show DifferentiableAt ℝ zeta ((0:ℝ)*co 0) by simpa using G).comp 0
      (differentiableAt_id.mul D)
  have V (i : Fin 8) : DifferentiableAt ℝ (fun t => wave t i) 0 := by
    fin_cases i <;> first | exact G | exact G.pow 2 | exact G' | exact G'.star | exact differentiableAt_const _
  have B (i : Fin 8) : DifferentiableAt ℝ (fun t => amp i * wave t i) 0 := (V i).const_mul _
  have H (p : Wave) : ∃ c : ℝ, 0<c ∧ ∀ᶠ t in 𝓝 (0:ℝ), ‖f t p-f 0 p‖ ≤ c*‖t‖ := by
    have e : DifferentiableAt ℝ (fun t => f t p) 0 := by
      by_cases a : p∈hit
      · simp only [hit,Finset.mem_insert,Finset.mem_singleton] at a
        rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact B 0
        · exact B 1
        · exact B 2
        · exact B 3
        · exact B 4
        · exact B 5
        · exact B 6
        · exact B 7
        · exact (B 0).star
        · exact (B 1).star
        · exact (B 2).star
        · exact (B 3).star
        · exact (B 4).star
        · exact (B 5).star
        · exact (B 6).star
        · exact (B 7).star
      simp only [f,walk,out a];exact differentiableAt_const _
    obtain ⟨c,p,h⟩ := e.isBigO_sub.exists_pos
    exact ⟨c,p,by simpa only [sub_zero] using h.bound⟩
  choose c u E using H
  let D := ∑ p ∈ Box 4, (c p*W m p)^2
  have N : 0≤D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt D+1,by positivity,?_⟩
  filter_upwards [(eventually_all_finite (Box 4).finite_toSet
    (p:=fun p t => ‖f t p-f 0 p‖ ≤ c p*‖t‖)).mpr (fun p _ => E p)] with t ht
  apply finiteSob (K:=4) _ (by positivity)
  · calc
      _ ≤ ∑ p ∈ Box 4, (c p*W m p)^2*‖t‖^2 := by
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
    simp [f,walk,(initial _).2.2 p hp]


end Quint
end

-- Source module Fifth
noncomputable section
namespace Quint
open Set Filter Topology
open scoped Classical ComplexConjugate
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open XL XL.Link XL.Square XL.PDE XL.NS XL.NS.PDEFlow XL.Code XP XR
variable {K m : ℕ} {x : NS.Field} {J : Finset Key} {ν : ℝ}
variable {t : ℝ}
theorem compatible (p : 0≤t) (l : t≤1) : Match ∅ (walk t) center := by
  refine ⟨normF _ (unitWave p l),?_,?_,by simp⟩
  · have a : F4 ∉ hit := by decide
    rw [walk,center,out a,out a]
  change (adv (fld (wave t)) F4).re=(adv (fld 1) F4).re
  rw [H,H]
  simp [obs,wave,pow_two,Complex.mul_im,zeta];ring
theorem exactPath (p : 0≤t) (l : t≤1) :
    rawT (walk t)-rawT center=2*t*(co (t*co t)-co t^2)*(1-co t) := by
  rw [walk,center,R,R,show res 1=0 by simp [res],sub_zero]
  have g : zeta t^2 * conj (zeta (t*co t))*conj (zeta t)=zeta t*conj (zeta (t*co t)) := by
    have e : zeta t * conj (zeta t)=1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,circle p l];norm_num
    linear_combination zeta t*conj (zeta (t*co t))*e
  simp [res,wave,g]
  simp [pow_two,zeta,Complex.mul_im,Complex.mul_re]
  nlinarith only [congrArg (fun x => t*co t*x) (trig p l).1]
theorem lower (p : 0≤t) (l : t≤1) :
    1/2*t^5 ≤ |rawT (walk t)-rawT center| := by
  obtain ⟨a,b,c⟩ := trig p l
  obtain ⟨i,j⟩ := innerSmall p l
  obtain ⟨d,e,f⟩ := trig i j
  have E : co (t*co t)^2-(co t^2)^2=t^2 := by
    linear_combination d - co t^2*a - a
  have n : co t^2≤co (t*co t) := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<co t^2+co (t*co t) by linarith)]
  have g : t^2/2≤co (t*co t)-co t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr n) (show 0≤2-co (t*co t)-co t^2 by linarith)]
  have h : t^2/2≤1-co t := by nlinarith [sq_nonneg (co t-1)]
  rw [exactPath p l]
  refine le_trans ?_ (le_abs_self _)
  rw [show (1:ℝ)/2*t^5=2*t*(t^2/2)*(t^2/2) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left g (by positivity)) h (by positivity)
    (mul_nonneg (by positivity) (sub_nonneg.mpr n))
theorem quintic (hv : 0<ν) (hm : 12≤m) :
    ForecastRate 4 m ν ∅ center 5 := by
  have B : Initial 4 center := initial 1
  apply viaWidth hv hm B
  intro w mx
  obtain ⟨C,c,A⟩ := lip m
  obtain ⟨L,hL,E⟩ := estimate m
  refine ⟨1/2*(1/C)^5,L,by positivity,hL,?_⟩
  have lim : Tendsto (fun d : ℝ => d/C) small (𝓝 0) := by
    simpa [Pi.div_def] using ((continuous_id.div_const C).tendsto (0:ℝ)).mono_left
      (show small ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [lim.eventually A,E,Ioo_mem_nhdsGT c] with d hd he pd
  have t := div_pos pd.1 c
  have l : d/C≤1 := (div_le_iff₀ c).mpr (by linarith [pd.2])
  let y : Shell 4 ∅ center := ⟨walk (d/C),initial _,by simpa only [Finset.coe_empty] using compatible t.le l⟩
  rw [Real.norm_eq_abs,abs_of_pos t,show C*(d/C)=d by field_simp,walk0] at hd
  rw [show (5:ℝ)=↑(5:ℕ) by norm_num,Real.rpow_natCast]
  constructor
  · rw [mul_assoc,←mul_pow,show 1/C*d=d/C by ring]
    exact (lower t.le l).trans ((mx d).2 (reached y (m:=m) (d:=d) hd))
  rcases (mx d).1 with ⟨l,_⟩|⟨v,hv',e⟩
  · exact (l.asymm pd.1).elim
  rw [←e]
  exact he ⟨wire v,hv'.1,hv'.2.1⟩ hv'.2.2
theorem noFour (hv : 0<ν) (hm : 12≤m) :
    ¬ExactOne 4 m ν ∅ center ∧ ∀ r : ℝ, ForecastRate 4 m ν ∅ center r → 4<r := by
  exact ⟨disjointRate (quintic hv hm),fun _ h => by rw [uniqueRate h (quintic hv hm)];norm_num⟩
end Quint
end
