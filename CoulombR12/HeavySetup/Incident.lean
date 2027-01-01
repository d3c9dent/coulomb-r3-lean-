import CoulombR12.HeavySetup.Uniform

/-! All incident edges except the retained heavy pair are light, including edges outside the enlarged graph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.HeavySetup
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
open CoulombR3.Section4.Marginal (trial)
open TwoObserved (Peak)
set_option synthInstance.maxSize 1800
variable {n k : ℕ} {a σ H D d M Q Y m₀ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₁}
    {U : Full n} {r : Route w U} {g : Mount r} {c : Pick r}
    {e : LocalEdge h.P} {i j : Fin n}
    {p : Core r.q r.J → RoughPin} {x : PhasePoint}

lemma edge (o : h.o = some e) (m : i ∈ h.G.verts) (q : i ≠ j)
    (off : s(i,j) ≠ name e) : bulkWeight h.P F.base.T A.A i j ≤ (n:ℝ)^μ₁ := by
  rw [Graph.reads h.tr.setup.toSetup (B:=F.base) h.tr.first.mem.2 A h.hn h.hc i j q]
  let f := labels h.hn h.hc s(i,j)
  have t : name f = s(i,j) := labels_spec _ _ _ q
  have d : f.left ∈ h.G.verts ∨ f.right ∈ h.G.verts := by
    rcases Residence.same_at t with ⟨l,_⟩|⟨_,l⟩
    · exact .inl (l.symm ▸ m)
    exact .inr (l.symm ▸ m)
  have b := PairKernel.boundary h.tr h.final h.small h.mode f d
    (fun v => off (t.symm.trans (congrArg name (Option.some.inj (v.trans o)))))
  rw [PairKernel.Light,h.count] at b
  exact b

variable (host : h.G = Seeds.graphOf r) (o : h.o = some e) (att : g.Attached e)
include host o att

lemma first : AnchorFlight.light F.extended A.A μ₁ h.P e.left e.right := by
  intro k d u
  have m := TwoObserved.coded h host g.left
  rw [att.1] at m
  apply edge o m d
  intro v
  rcases Residence.same_at (e:=e) v.symm with ⟨_,a⟩|⟨b,_⟩
  · exact u a
  exact d b

lemma second : AnchorFlight.light F.extended A.A μ₁ h.P e.right e.left := by
  intro k d u
  have m := TwoObserved.coded h host g.right
  rw [att.2] at m
  apply edge o m d
  intro v
  rcases Residence.same_at (e:=e) v.symm with ⟨_,a⟩|⟨b,_⟩
  · exact d a
  exact u b

lemma other (y : r.J.verts) (f : g.free y) :
    AnchorFlight.unfixed F.extended A.A μ₁ h.P (code r y) := by
  intro j ne
  apply edge o (TwoObserved.coded h host y) ne
  intro v
  rcases Residence.same_at (e:=e) v.symm with ⟨a,_⟩|⟨_,b⟩
  · exact f.1 (Spread.inject r.J (a.symm.trans att.1.symm))
  exact f.2 (Spread.inject r.J (b.symm.trans att.2.symm))

end
end CoulombR12.HeavySetup
