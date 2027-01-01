import CoulombR12.Propagation.Uniform

/-! Measurable distance to finitely many centres, with a floor determined by one global pivot. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Repetition
variable {V E : Type} {J : ℕ} {s N C L : ℝ}

structure Model (J : ℕ) where
  pivot : ℝ
  factor : ℝ
  floor : 1 ≤ factor
  centre : Fin J → ℝ

namespace Model
variable (p : Model J)

def closest (t : ℝ) : ℝ := ⨅ i, |t - p.centre i|
def fee (t : ℝ) := max (p.closest t) (|t - p.pivot| / p.factor)

lemma near (t) (i : Fin J) : p.closest t ≤ |t - p.centre i| :=
  ciInf_le (Set.finite_range _).bddBelow i

lemma far (t) : |t - p.pivot| ≤ p.factor * p.fee t :=
  (div_le_iff₀' (lt_of_lt_of_le zero_lt_one p.floor)).mp (le_max_right ..)

lemma meas : Measurable p.closest := by
  unfold closest
  exact Measurable.iInf (f := fun i t => |t - p.centre i|) (fun _ => by fun_prop)

lemma measurable : Measurable p.fee :=
  p.meas.max ((measurable_id.sub measurable_const).abs.div_const _)

def single (J : ℕ) (z : ℝ) : Model J := ⟨z,1,le_rfl,fun _ => z⟩

variable [NeZero J]

lemma nn (t) : 0 ≤ p.closest t := le_ciInf (fun _ => abs_nonneg _)

lemma attains (t) : ∃ i, |t - p.centre i| ≤ p.fee t := by
  obtain ⟨i,m⟩ := Finite.exists_min (fun i => |t - p.centre i|)
  exact ⟨i,(show |t - p.centre i| ≤ p.closest t from le_ciInf m).trans (le_max_left ..)⟩

lemma single_fee (z t) : (single J z).fee t = |t - z| := by
  simp [fee,closest,single]

def cells (a : E → Model J) : Cells E J where
  pivot e := (a e).pivot
  tile e t := ((a e).attains t).choose
  centre e := (a e).centre
  factor e := (a e).factor
  floor e := (a e).floor
  radius e := (a e).fee
  measurable e := (a e).measurable
  local_le e t := ((a e).attains t).choose_spec
  far_le e := (a e).far

end Model

end
end CoulombR12.Centres
