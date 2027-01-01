import CoulombR12.Detail.ProbeTransfer

/-! Uniform constants in R12 (p:test). The net and concentration estimates of ATG Section1.ProbeProof determine constants before the exponent or the scale list is specified. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Detail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

theorem uniform_probe_event (B : VlasovBackground) (k_star : ℕ) :
    ∃ Cnet Ccard Cconc cconc : ℝ,
      0 < Cnet ∧ 0 < Ccard ∧ 0 < Cconc ∧ 0 < cconc ∧ ∀ γ : ℝ, 0 < γ → γ < 1/20 → ∃ N0 : ℕ,
        ∀ (N : ℕ), N0 ≤ N →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
          (m : ℕ), m ≤ N → ∀ (R : Fin m → ℝ),
          (∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r ∧
            R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) →
          ∃ (PN : ProbeNets B N k_star m R Cnet Ccard) (E : Set Ω),
            MeasurableSet E ∧
              S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
              ∀ ω ∈ E, (ProbeNetsGood B PN S Cconc ω ∧
                ∀ j : Fin N, ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0) := by
  obtain ⟨Cnet, Cexp, hCnet, hCexp, hNets⟩ := probe_exists_probeNets B k_star
  let c0 : ℝ := min (1 / (10 * Cnet)) 1
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    exact lt_min (by positivity) zero_lt_one
  have hc0le1 : c0 ≤ 1 := min_le_right _ _
  have hCnetc0 : Cnet * c0 ≤ 1 / 10 := probe_Cnet_mul_min_le Cnet hCnet
  let Ccard : ℝ := Cexp * (1 + c0⁻¹)
  have hCcard_pos : 0 < Ccard := by
    dsimp [Ccard]
    positivity
  obtain ⟨Cconc, cconc, N0conc, hCconc, hcconc, hconc⟩ :=
    probe_probeConcentration_data B k_star
  refine ⟨Cnet, Ccard, Cconc, cconc, hCnet, hCcard_pos, hCconc, hcconc,?_⟩
  intro γ hγ0 hγ1
  obtain ⟨Nbig, hBigN⟩ := probe_exists_N0_Step3BigN k_star γ hγ0 hγ1
    Ccard Cconc cconc hCcard_pos.le hCconc hcconc
  obtain ⟨Nscale, hScaleN⟩ := probe_exists_N0_step3ScaleOK (γ := γ) hγ0 hγ1
    c0 hc0pos hc0le1
  refine ⟨max (max N0conc Nscale) (max Nbig 3), ?_⟩
  intro N hN Ω _ S m hm R hR
  have hNc : N0conc ≤ N := by omega
  have hNs : Nscale ≤ N := by omega
  have hNb : Nbig ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hScale := hScaleN N hNs
  have hL : 1 ≤ probeLog N := hScale.1
  have hRlo : ∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r := fun r => (hR r).1
  have hRhi : ∀ r : Fin m, R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := fun r => (hR r).2
  have hscale : ∀ r : Fin m, ProbeScaleOK N (R r) :=
    fun r => hScale.2.2.2 (R r) (hR r).1 (hR r).2
  have hPN : Nonempty (ProbeNets B N k_star m R Cnet Ccard) :=
    hNets N m R c0 hc0pos hc0le1 hCnetc0 hN3 hL hscale hScale.2.1 hScale.2.2.1
  obtain ⟨PN⟩ := hPN
  have hBig := hBigN N hNb
  obtain ⟨E, hmeas, hprob, hgood⟩ :=
    probe_step3_event_support (B := B) (k_star := k_star) (γ := γ) hγ0
      (Cnet := Cnet) (Ccard := Ccard) (Cconc := Cconc) (cconc := cconc)
      (N0conc := N0conc) N m R hN3 hm hL hCcard_pos.le hCconc hcconc
      hRlo hRhi hscale hconc hNc hBig PN S
  exact ⟨PN, E, hmeas, hprob, hgood⟩

theorem uniform_closed (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ < 1/20 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
      ∀ (m : ℕ), m ≤ N → ∀ (R : Fin m → ℝ),
        (∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r ∧
          R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) →
        ∃ E : Set Ω, MeasurableSet E ∧
          S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
          ∀ ω ∈ E, probeGood S k_star C m R ω := by
  obtain ⟨Csingle, hCsingle_pos, hsingle⟩ := probeSingleBounds_of_isProbeMember B k_star
  obtain ⟨Cnet, Ccard, Cconc, _, hCnet, hCcard, hCconc, _, event⟩ :=
    uniform_probe_event.{u} B k_star
  obtain ⟨Cwin, hCwin_pos, transfer⟩ :=
    uniform_transfer.{u} B k_star Cnet Ccard Cconc hCnet hCcard hCconc
  let C : ℝ := max Cwin Csingle
  have hCpos : 0 < C := lt_of_lt_of_le hCwin_pos (le_max_left _ _)
  have hCwin_le : Cwin ≤ C := le_max_left _ _
  have hCsingle_le : Csingle ≤ C := le_max_right _ _
  refine ⟨C,hCpos,?_⟩
  intro γ hγ0 hγ1
  obtain ⟨N0step,hstep3⟩ := event γ hγ0 hγ1
  obtain ⟨Nwin,hwinN⟩ := transfer γ hγ0 hγ1
  refine ⟨max (max N0step Nwin) 256, ?_⟩
  intro N hN Ω _ S m hm R hR
  have hNstep : N0step ≤ N := by omega
  have hNwin : Nwin ≤ N := by omega
  have hN256 : 256 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hL0 : 0 ≤ probeLog N := by
    simpa [probeLog] using Real.log_nonneg hNge1
  have hh0 : 0 ≤ probeH N := (probeH_pos (by omega : 1 < N)).le
  have hN0 : 0 ≤ (N : ℝ) := hNpos.le
  obtain ⟨PN, E, hmeas, hprob, hgood⟩ := hstep3 N hNstep S m hm R hR
  refine ⟨E, hmeas, hprob, ?_⟩
  intro ω hω
  obtain ⟨hgoodNets, hsupport⟩ := hgood ω hω
  intro r s hs0 hsT k TG i hIs
  have hRrpos : 0 < R r :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (hR r).1
  have hRrle1 : R r ≤ 1 := by
    have hle : R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := (hR r).2
    have hexp : (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) ≤ (N : ℝ) ^ (0 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hNge1
      linarith [hγ1]
    simpa using hle.trans hexp
  have hRrlow : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R r := by
    have hle : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
      apply Real.rpow_le_rpow_of_exponent_le hNge1
      linarith [hγ0]
    exact hle.trans (hR r).1
  have hRr0 : 0 ≤ R r := hRrpos.le
  have hSingleC : probeSingleBounds (TG.x i) (TG.v i)
      (fun j t => S.Y j t ω) (fun j t => S.U j t ω) (R r) s C := by
    by_cases hs : 0 < s
    · have hSingleConc := hsingle hN256 S ω (R r) s hRrpos hRrle1 hs hsT hRrlow
        (k := k) (TG := TG) (i := i) hIs
      exact probeSingleBounds_mono (R := R r) (C := Csingle) (C' := C)
        hRr0 hL0 hCsingle_le hSingleConc
    · have hs0eq : s = 0 := le_antisymm (le_of_not_gt hs) hs0
      subst hs0eq
      exact probeSingleBounds_zero (C := C) hCpos.le hRrpos hL0
  have hWindowConc := hwinN N hNwin hN3 S m hm R hR PN ω hgoodNets hsupport
    r s hs0 hsT TG i hIs
  have hWindowC := probeWindowBounds_mono (B := B) (N := N)
    (X := TG.x i) (X' := TG.v i) (Y := fun j t => S.Y j t ω) (U := fun j t => S.U j t ω)
    (R := R r) (s := s) (C := Cwin) (C' := C)
    hN0 hRr0 hL0 hh0 hCwin_le hWindowConc
  exact ⟨hSingleC, hWindowC⟩

/-- Proposition on uniform tests, including arbitrary interval endpoints. -/
theorem proposition_test (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ < 1/20 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
      ∀ (m : ℕ), m ≤ N → ∀ (R : Fin m → ℝ),
        (∀ r : Fin m, (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R r ∧
          R r ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) →
        ∃ E : Set Ω, MeasurableSet E ∧
          S.P.real E ≥ 1 - Real.exp (-((N : ℝ) ^ γ)) ∧
          ∀ ω ∈ E, probeAll S k_star C m R ω := by
  obtain ⟨C,hC,event⟩ := uniform_closed.{u} B k_star
  refine ⟨C,hC,?_⟩
  intro γ hγ0 hγ1
  obtain ⟨n,H⟩ := event γ hγ0 hγ1
  refine ⟨n,?_⟩
  intro N hn Ω _ S m hm R hR
  obtain ⟨E,me,pr,good⟩ := H N hn S m hm R hR
  refine ⟨E,me,pr,?_⟩
  intro ω hw r s hs ht k TG i hi
  obtain ⟨one,win⟩ := good ω hw r s hs ht TG i hi
  exact ⟨one,allWindows_of_closed win⟩

end
end CoulombR12.Detail
