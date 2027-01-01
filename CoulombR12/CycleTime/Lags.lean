import CoulombR12.CycleTime.Band

/-! A common local or integrated estimate for two dates, uniform on every lag bin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTime
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}

def level (J d q u : ℝ) := J / (d^2 * (q*u)^3)

def Tariff (K : Set PhasePoint) (U : Motion) (p q r u C J : ℝ) (X : Set Dates) :=
  ∀ d : ℝ, 0 < d → d ≤ 2 → ∃ E : Set Dates, MeasurableSet E ∧
    (∀ t ∈ X, d ≤ |t.2-t.1| → |t.2-t.1| ≤ C*d → t ∈ E) ∧
    (∫⁻ t in E, energy K U p q r u t) ≤ ENNReal.ofReal (level J d q u)

def localDates (F : FlowData a T) : Set Dates :=
  dates a T ∩ {t | |t.2-t.1| ≤ Local.localTime F.toDensity.M}

theorem rapid (F : FlowData a T) (H : Force T) (m : MeasurableSet K)
    (cp : 0 < C) (rp : 0 < R) (v : volume K ≤ ENNReal.ofReal R)
    (p₁ : 0 < p) (q₁ : 0 < q) (p₂ : 0 < r) (q₂ : 0 < u) :
    Tariff K (orbit F.toDensity H) p q r u C (4*C*fee R) (localDates F) := by
  intro d dp _
  have e : MeasurableSet (nearBand F C d 0 0 0 0) :=
    band_m.inter (measurableSet_le (measurable_snd.sub measurable_fst).abs measurable_const)
  exact ⟨_,e,fun _ h l k => ⟨⟨⟨h.1,l,fun _ => by simp,fun _ => by simp⟩,k⟩,h.2⟩,
    near_cost F H m cp dp rp v p₁ q₁ p₂ q₂⟩

def allowance (C R N η L : ℝ) := 4*C*fee R + 4*N^η*L^3

theorem ordinary (F : FlowData a T) (H : Force T) (m : MeasurableSet K)
    (cp : 0 < C) (rp : 0 < R) (v : volume K ≤ ENNReal.ofReal R)
    (paid : CycleLong.Price F.toDensity K a (Local.localTime F.toDensity.M) D B η n)
    (k : H.cost ≤ 1) (l : 1 ≤ L) (b : H.cost ≤ L*r) (pl : p ≤ D) (rl : (n:ℝ)^(-B) ≤ r)
    (p₁ : 0 < p) (q₁ : 0 < q) (p₂ : 0 < r) (q₂ : 0 < u) :
    Tariff K (orbit F.toDensity H) p q r u C (allowance C R n η L) (far a T 0 p q r u) := by
  intro d dp small
  let E := nearBand F C d p q r u
  let G := far a T (Local.localTime F.toDensity.M) p q r u
  have e : MeasurableSet E :=
    band_m.inter (measurableSet_le (measurable_snd.sub measurable_fst).abs measurable_const)
  refine ⟨E ∪ G,e.union far_m,?_,?_⟩
  · intro t h l k
    rcases le_total |t.2-t.1| (Local.localTime F.toDensity.M) with a|a
    · exact Or.inl ⟨⟨⟨h.1,l,h.2.2⟩,k⟩,a⟩
    exact Or.inr ⟨h.1,a,h.2.2⟩
  have j := paid H L p q r u k l b p₁ pl q₁ rl q₂
  have f := near_cost (p':=p) (q':=q) (r':=r) (u':=u) F H m cp dp rp v p₁ q₁ p₂ q₂
  refine (lintegral_union_le _ _ _).trans ((add_le_add f j).trans ?_)
  have fr := fee_pos rp
  have lp := zero_lt_one.trans_le l
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold level allowance
  rw [add_div]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = d^2 * ((n:ℝ)^η*L^3*(q*u)^3) := by ring
    _ ≤ 4 * ((n:ℝ)^η*L^3*(q*u)^3) := by gcongr; nlinarith
    _ = _ := by ring

end
end CoulombR12.CycleTime
