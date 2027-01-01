import CoulombR12.Centres.Transfer

/-! The selected support has the rank and path bounds in both histories, with exactly the R12 weights. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {u : LocalEdge P} {v : LocalEdge Q}
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior Diagonal
variable {R : Rules (Fin n)} {J : Family (Fin n)} {i j₀ : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk i j₀}
variable {ζ W L : ℝ} {U : Finset (Sym2 (Fin n))}

def rules (w : Coordinates.Range) (H : Full n) (U : Finset (Sym2 (Fin n))) (D₀ : ℝ) :
    Rules (Fin n) := ⟨H,U,∅,⌈D₀*Real.log n⌉₊,0,w.K,w.g,w.δ⟩

def Bags (w : Coordinates.Range) (ζ ε D₀ Z : ℝ) (n : ℕ) :=
  ∀ {U : Finset (Sym2 (Fin n))} {H : Full n} (m : Sym2 (Fin n) → ℝ)
    (s : Sym2 (Fin n) → Fin (blockCount n) → ℝ),
    (∀ e, 0 < m e) → (∀ e i, 0 ≤ s e i) → (∀ e, ∑ i, s e i = m e) →
    Exterior.Selected w.K w.g w.R w.δ w.α ε ζ D₀ Z n U H m s →
    let R := rules w H U D₀
    RangeData R w.R ∧ ∀ (J : Family (Fin n)) {i j : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk i j},
      Along R J p → BagBound R J w.R n D₀ ε w.α m

theorem bags (p : Scales.Tiny w ε) (z : 2*ε < ζ) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → ∀ᶠ n : ℕ in atTop, Bags w ζ ε D₀ Z n := by
  filter_upwards [prepare_bags w.hk w.hd (w.hd'.trans w.hu) w.ha p.1 z w.ar] with Z h D₀ dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h D₀ dp)] with n a U H m s t q g r
  exact a U H m t s q g r

lemma sum_pos (x : Dates.Ready D A w.p Λ d M P) (f : Sym2 (Fin n) → LocalEdge P) (e) :
    0 < sums B A f P.t₁ e := x.setup.total_pos B A (f e) ⟨x.date.le,le_rfl⟩

lemma stamp_sum (x : Dates.Ready D A w.p Λ d M P) (hn : 3 ≤ n)
    (f : Sym2 (Fin n) → LocalEdge P) (e) :
    ∑ j, Graph.stamps B A hn f P.t₁ e j = sums B A f P.t₁ e :=
  x.setup.sum_stamps _ _ _ ⟨x.date.le,le_rfl⟩ _

theorem both (x : Response.Sample F w cal A Λ β d M ε D₀ Z H T.size T.l.one)
    (y : Response.Sample F w cal A Λ β d M ε D₀ Z H T.size T.r.one)
    (eq : flags F.base A.ψ (l T) = flags F.base A.ψ (rgt T)) (b : Bags w A.ζ ε D₀ Z n) :
    let R := rules w H (flags F.base A.ψ (l T)) D₀
    RangeData R w.R ∧ ∀ (J : Family (Fin n)) {i j : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk i j},
      Along R J p → BagBound R J w.R n D₀ ε w.α (joined T F.base A) := by
  have g := b _ _ (sum_pos x.data (l T)) (stamp_nn _ _ _ _) (stamp_sum x.data T.size (l T)) x.chosen
  have h := b (U:=flags F.base A.ψ (rgt T)) _ _ (sum_pos y.data (rgt T)) (stamp_nn _ _ _ _) (stamp_sum y.data T.size (rgt T)) y.chosen
  rw [← eq] at h
  exact ⟨g.1,fun J _ _ _ tr => join_bags
    (fun i => (sum_pos x.data (l T) i).le) (fun i => (sum_pos y.data (rgt T) i).le)
    (g.2 J tr) (h.2 J tr)⟩

end
end CoulombR12.Centres
