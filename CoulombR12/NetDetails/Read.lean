import CoulombR12.NetDetails.Simultaneous

/-! Extracting the average deviations and the support assertion on the common event. Grid endpoints need no auxiliary bound on their integer indices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.NetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

open ConcentrationDetails
variable {R₀ : Fin m → ℝ} {S : CharacteristicSample B n Ω}
  {T : Tables B K n R₀ C D} {j : Fin n} {ω : Ω}

theorem original (h : ω ∉ failures T S j) :
    ∀ l, B.f 0 (S.Z l ω) ≠ 0 ∧ ‖(S.Z l ω).1‖ + ‖(S.Z l ω).2‖ ≤ B.C0 := by
  intro l
  have u : B.f 0 (S.Z l ω) ≠ 0 := fun q => h (Or.inl ⟨l,q⟩)
  exact ⟨u,B.hf_support 0 ⟨le_rfl,B.hT.le⟩ _ u⟩

theorem read (h : ω ∉ failures T S j)
    (p : Point B n m) (q : Fin (T p).size) (a b : ℕ)
    (l : timeGridPoint n a ≤ timeGridPoint n b) (e : timeGridPoint n b ≤ endPoint p)
    (d : timeGridPoint n b - timeGridPoint n a ≤ 2*probeH n) :
    let z := (T p).row q
    let J := Icc (timeGridPoint n a) (timeGridPoint n b)
    ∀ r, let g := tests B z.x z.v (R₀ p.1) J r
         |(∑ i, g (S.Z i ω)) / (n:ℝ) - ∫ η, g (S.Z j η) ∂S.P| < R₀ p.1 * probeH n := by
  intro z J r g
  have np : 1 ≤ n := Nat.zero_lt_of_lt j.isLt
  have u := e.trans (times p).2
  let y : Entry T := ⟨p,q,⟨a,to_grid np (l.trans u)⟩,⟨b,to_grid np u⟩⟩
  have f : ω ∉ rejects T S j y := fun v => h (Or.inr (mem_iUnion.mpr ⟨y,v⟩))
  have a₀ : 0 ≤ timeGridPoint n a := by unfold timeGridPoint timeGridStep; positivity
  unfold rejects at f
  dsimp only [y] at f
  rw [ite_eq_left ⟨a₀,l,e,d⟩] at f
  have t : ω ∉ bad S j (R₀ p.1) g := fun e => f (mem_iUnion.mpr ⟨r,e⟩)
  have h₀ : (0:ℝ) < n := by exact_mod_cast np
  have eq (A M : ℝ) : |A/(n:ℝ)-M| = |A-(n:ℝ)*M|/(n:ℝ) := by
    rw [show |A-(n:ℝ)*M|/(n:ℝ) = |(A-(n:ℝ)*M)/(n:ℝ)| by rw [abs_div,abs_of_pos h₀] ]
    congr 1
    field_simp
  rw [eq,div_lt_iff₀ h₀,mul_comm _ (n:ℝ),←mul_assoc]
  exact lt_of_not_ge t

end
end CoulombR12.NetDetails
