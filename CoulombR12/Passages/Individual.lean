import CoulombR3.Section2.LocalBulk

/-! Keep separate primitives for the two labels. The two suprema
are allowed to be attained at different dates. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Individual
variable {N : ℕ} {P : GroupSystem N} {B : VlasovBackground} {Ω : Type*} [MeasurableSpace Ω]
  {S : CharacteristicSample B N Ω} {w : Ω} {s ε : ℝ}


/-- The one-particle corrected velocity has just the mutual interaction and
the background field in its integral equation. -/
theorem equation {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω}
    {s : ℝ} {P : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P)
    {i j : Fin N} (hij : i ≠ j) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    let u := fun t => P.v i t - bulkRemainderIntegral B P i {j} t
    u b - u a = ∫ t in a..b, (bulkPairForce P i j t + B.E t (P.x i t)) := by
  have ht₀ := (isPhysical_facts hP).1
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) s := by
    rw [uIcc_of_le ht₀]
    exact uIcc_subset_Icc ha hb
  have hr :
      bulkRemainderIntegral B P i {j} b - bulkRemainderIntegral B P i {j} a =
        ∫ t in a..b, bulkRemainderIntegrand B P i {j} t := by
    rcases le_total a b with h | h
    · exact bulkRemainderIntegral_sub_eq hP i {j} ha.1 h hb.2
    · have hh := bulkRemainderIntegral_sub_eq hP i {j} hb.1 h ha.2
      calc
        _ = -(bulkRemainderIntegral B P i {j} a - bulkRemainderIntegral B P i {j} b) := by abel
        _ = _ := by rw [hh, intervalIntegral.integral_symm, neg_neg]
  have hPij : IntervalIntegrable (bulkPairForce P i j) volume a b := by
    have hh := intervalIntegrable_bulkPairForce_sum hP i ({j} : Finset (Fin N)) (by simp [hij])
    simpa only [Finset.sum_singleton] using hh.mono_set hsub
  have hEi : IntervalIntegrable (fun t => B.E t (P.x i t)) volume a b := by
    have h0 := (isPhysical_facts hP).2.2.1
    have h1 := (isPhysical_facts hP).2.2.2.1
    have hx : ContinuousOn (P.x i) (Icc 0 s) := by simpa only [h0, h1] using P.hx_cont i
    have hc : ContinuousOn (fun t => B.E t (P.x i t)) (Icc 0 s) :=
      B.hE_cont.comp (continuousOn_id.prodMk hx) (fun t ht => ⟨⟨ht.1, ht.2.trans hP.2.1⟩, trivial⟩)
    exact (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hRi := (intervalIntegrable_bulkRemainderIntegrand hP i {j}).mono_set hsub
  have hsplit (t : ℝ) :
      (∑ l ∈ Finset.univ.filter (fun l : Fin N => l ≠ i), bulkPairForce P i l t) =
        bulkRemainderIntegrand B P i {j} t + (bulkPairForce P i j t + B.E t (P.x i t)) := by
    have h := bulkRemainderIntegrand_eq_add_of_subset B P i
      (show (∅ : Finset (Fin N)) ⊆ {j} from Finset.empty_subset _) (by simp [hij]) t
    have h' : (∑ l ∈ Finset.univ.filter (fun l : Fin N => l ≠ i), bulkPairForce P i l t) -
        B.E t (P.x i t) = bulkRemainderIntegrand B P i {j} t + bulkPairForce P i j t := by
      simpa [bulkRemainderIntegrand] using h
    calc
      _ = ((∑ l ∈ Finset.univ.filter (fun l : Fin N => l ≠ i), bulkPairForce P i l t) -
          B.E t (P.x i t)) + B.E t (P.x i t) := by abel
      _ = _ := by rw [h']; abel
  have hv := physical_v_sub_eq hP i ha hb
  simp_rw [hsplit] at hv
  rw [intervalIntegral.integral_add hRi (hPij.add hEi)] at hv
  dsimp only
  rw [show P.v i b - bulkRemainderIntegral B P i {j} b -
      (P.v i a - bulkRemainderIntegral B P i {j} a) =
        (P.v i b - P.v i a) -
          (bulkRemainderIntegral B P i {j} b - bulkRemainderIntegral B P i {j} a) by abel,
    hv, hr]
  abel

def g (B : VlasovBackground) (P : GroupSystem N) (i j : Fin N) :=
  bulkRemainderIntegral B P i {j}

@[simp] lemma at_zero (B : VlasovBackground) (P : GroupSystem N) (i j : Fin N) :
    g B P i j 0 = 0 := by simp [g,bulkRemainderIntegral]

def magnitude (B : VlasovBackground) (P : GroupSystem N) (i j : Fin N) (s : ℝ) :=
  sSup ((fun t => ‖g B P i j t‖) '' Icc 0 s)

def signal (B : VlasovBackground) (e : LocalEdge P) (s : ℝ) :=
  magnitude B P e.left e.right s + magnitude B P e.right e.left s

def Isolated (B : VlasovBackground) (e : LocalEdge P) (ε : ℝ) :=
  signal B e P.t₁ ≤ ε * e.initialScale

theorem size (hP : IsPhysicalSystem B S w s P) (i j : Fin N) {a : ℝ}
    (an : 0 ≤ a) (aS : a ≤ P.t₁) :
    (∃ t ∈ Icc 0 a, ‖g B P i j t‖ = magnitude B P i j a) ∧
      ∀ t ∈ Icc 0 a, ‖g B P i j t‖ ≤ magnitude B P i j a := by
  have b : a ≤ s := aS.trans_eq hP.2.2.2.1
  have r : ContinuousOn (fun t => ‖g B P i j t‖) (Icc 0 a) :=
    (continuousOn_bulkRemainderIntegral hP i {j}).norm.mono (Icc_subset_Icc le_rfl b)
  have k := isCompact_Icc.image_of_continuousOn r
  exact ⟨k.sSup_mem ((nonempty_Icc.mpr an).image _),
    fun t ht => le_csSup k.bddAbove (mem_image_of_mem _ ht)⟩

theorem signal_le (hP : IsPhysicalSystem B S w s P) (e : LocalEdge P) {a D : ℝ}
    (an : 0 ≤ a) (aS : a ≤ P.t₁) :
    signal B e a ≤ D ↔ ∀ t ∈ Icc 0 a, ∀ u ∈ Icc 0 a,
      ‖g B P e.left e.right t‖ + ‖g B P e.right e.left u‖ ≤ D := by
  obtain ⟨⟨t,ht,l⟩,m⟩ := size hP e.left e.right an aS
  obtain ⟨⟨u,hu,r⟩,n⟩ := size hP e.right e.left an aS
  exact ⟨fun z v hv x hx => (add_le_add (m v hv) (n x hx)).trans z,
    fun h => by rw [signal,← l,← r]; exact h t ht u hu⟩

theorem signal_mono (hP : IsPhysicalSystem B S w s P) (e : LocalEdge P)
    {a b : ℝ} (an : 0 ≤ a) (ab : a ≤ b) (bS : b ≤ P.t₁) :
    signal B e a ≤ signal B e b := by
  have i := Icc_subset_Icc (le_refl (0:ℝ)) ab
  have h := (signal_le hP e (an.trans ab) bS).mp (le_refl _)
  exact (signal_le hP e an (ab.trans bS)).mpr (fun t ht u hu => h t (i ht) u (i hu))

theorem difference (hP : IsPhysicalSystem B S w s P) (e : LocalEdge P) {t : ℝ}
    (ht : t ∈ Icc 0 P.t₁) :
    ‖localPairCorrection B P e.left e.right t‖ ≤ signal B e P.t₁ := by
  have j := (signal_le hP e (ht.1.trans ht.2) le_rfl).mp (le_refl _)
  exact (norm_sub_le ..).trans (j t ht t ht)

theorem relative (hP : IsPhysicalSystem B S w s P) {e : LocalEdge P}
    (h : Isolated B e ε) : e.IsolatedAtSpeed B ε :=
  ⟨0,left_mem_Icc.mpr (hP.1.trans_eq hP.2.2.2.1.symm),
    fun _ ht => (difference hP e ht).trans h⟩

end Individual
end Passages
end
end CoulombR12
