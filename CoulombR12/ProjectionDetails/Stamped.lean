import CoulombR12.ProjectionDetails.Records
import CoulombR12.ProjectionDetails.Deletion

/-! The two projection estimates with the original edge-only cover law and the actual stamped factors of each class. An exponent r + p suffices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ProjectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
set_option synthInstance.maxSize 8192

open SimpleGraph
variable {V : Type u} {S : Type v} {G : SimpleGraph V} [Fintype V] [Fintype S]

theorem stamped
    {I : Type} [Fintype I] [DecidableEq I]
    (T : Finset (ConnStampedSubgraph G S)) (special : I)
    (p r : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) (hcard : Fintype.card I = p + 1)
    (F : Finset (Sym2 V)) (jRank : I → ℕ)
    (marks : T → Finset V) (X : T → I → Set (Sym2 V))
    (J : T → I → ConnStampedSubgraph G S)
    (hJ : ∀ H, IsExactCover H.1 p (J H))
    (hJedge : ∀ H i, (J H i).1.sub.edgeSet = H.1.1.sub.edgeSet \ X H i)
    (hXsub : ∀ H i, X H i ⊆ H.1.1.sub.edgeSet)
    (hXdisj : ∀ H, Pairwise (fun i j => Disjoint (X H i) (X H j)))
    (hXcover : ∀ H, Set.iUnion (X H) = H.1.1.sub.edgeSet)
    (hRank : ∀ H i, stampedRank F (J H i).1 = jRank i)
    (hMarks : ∀ H i, marks H ⊆ (J H i).1.sub.verts.toFinset ∧ (marks H).card ≤ r)
    (hClass : ∀ H i j, j ≠ i → j ≠ special → ∀ e ∈ X H j,
      {f ∈ (J H i).1.sub.edgeSet | edgeEquivOn (J H i).1.sub.edgeSet (marks H) e f} = X H j)
    (hXne : ∀ H i, (X H i).Nonempty)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    {D lam₀ : ℝ} (hD : 1 ≤ D) (hlam₀ : 0 ≤ lam₀)
    (hQ : PaperCover (penalizedWeight lam₀ W))
    (hcut : 1 / D ≤ lam₀ ∨ ∀ H : ConnStampedSubgraph G S, D < (edgeCount H.1 : ℝ) → W H = 0) :
    let m := r + p
    let C := ((r + 1 : ℕ) : ℝ) * (Real.exp 1 * (m.factorial : ℝ) * (p : ℝ)^m) * (2 + D)^m
    let kept (i : I) := Finset.univ.erase i
    let coords : T → I → Sym2 V → Option S := fun H i e =>
      if e ∈ X H i then H.1.1.stamp e else none
    ∃ B : ∀ i, ((j : kept i) → Sym2 V → Option S) → ℝ,
      (∀ i x, 0 ≤ B i x) ∧
      (∀ i x, (¬ ∃ H : T, (fun j : kept i => coords H j.1) = x) → B i x = 0) ∧
      (∀ i (H : T), B i (fun j => coords H j.1) =
        Real.exp (-(lam₀ * (edgeCount (J H i).1 : ℝ) / p)) * W (J H i)) ∧
      (∀ i, (∑ x, B i x) ≤ C * rankSum F W (jRank i)) ∧
      (∑ H : T, W H.1)^p ≤ ∏ i, ∑ x, B i x ∧
      (∏ i, ∑ x, B i x) ≤ C ^ Fintype.card I * ∏ i, rankSum F W (jRank i) := by
  classical
  dsimp only
  let coords : T → I → Sym2 V → Option S := fun H i e =>
    if e ∈ X H i then H.1.1.stamp e else none
  have hcoords (H : T) (i : I) (e : Sym2 V) : coords H i e ≠ none ↔ e ∈ X H i := by
    by_cases he : e ∈ X H i
    · simp [coords, he, (H.1.1.stamp_support e).mpr (hXsub H i he)]
    · simp [coords, he]
  have hstamp : Function.Injective coords := by
    intro H K heq
    apply Subtype.ext
    have hHne : H.1.1.sub.edgeSet.Nonempty := (hXne H special).mono (hXsub H special)
    apply recover hHne
    funext e
    by_cases he : e ∈ H.1.1.sub.edgeSet
    · rw [← hXcover H, Set.mem_iUnion] at he
      obtain ⟨i, hi⟩ := he
      have hn : coords K i e ≠ none := by rw [← heq]; exact (hcoords H i e).mpr hi
      have hk := (hcoords K i e).mp hn
      simpa [coords, hi, hk] using congrFun (congrFun heq i) e
    · have heK : e ∉ K.1.1.sub.edgeSet := by
        rw [← hXcover K, Set.mem_iUnion]
        rintro ⟨i, hi⟩
        have hn : coords H i e ≠ none := by rw [heq]; exact (hcoords K i e).mpr hi
        exact he (hXsub H i ((hcoords H i e).mp hn))
      rw [H.1.1.stamp_eq_none_of_not_mem he, K.1.1.stamp_eq_none_of_not_mem heK]
  let kept : I → Finset I := fun i => Finset.univ.erase i
  let Valid (i : I) (x : (j : kept i) → Sym2 V → Option S) :=
    ∃ H : T, (fun j : kept i => coords H j.1) = x
  let source (i : I) (x : {x // Valid i x}) : T := Classical.choose x.2
  have hsource (i : I) (x : {x // Valid i x}) : (fun j : kept i => coords (source i x) j.1) = x.1 :=
    Classical.choose_spec x.2
  have hcomp (H : T) (i : I) :
      (J H i).1.sub.edgeSet = ⋃ j : {j : I // j ≠ i}, X H j.1 := by
    rw [hJedge]
    ext e
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨he, hnot⟩
      rw [← hXcover H, Set.mem_iUnion] at he
      obtain ⟨j, hj⟩ := he
      exact ⟨⟨j, fun h => hnot (h ▸ hj)⟩, hj⟩
    · rintro ⟨j, he⟩
      exact ⟨hXsub H j.1 he, fun hi => (Set.disjoint_left.mp (hXdisj H j.2)) he hi⟩
  let Y (i : I) := {K : ConnStampedSubgraph G S // stampedRank F K.1 = jRank i}
  let project (i : I) (x : {x // Valid i x}) : Y i := ⟨J (source i x) i, hRank _ _⟩
  have hrecovery (i : I) (x : {x // Valid i x}) (H : T)
      (hx : (fun j : kept i => coords H j.1) = x.1) : (project i x).1 = J H i := by
    apply stampedPartition_projection_recovers (source i x).1 H.1 (J (source i x) i) (J H i)
      (X (source i x)) (X H) i ((hJ _).1 i) ((hJ H).1 i)
    · rw [← Set.ncard_pos (Set.toFinite _)]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one ((hJ _).2.1 i)
    · exact hcomp _ _
    · exact hcomp _ _
    · intro j hj e
      exact congrFun (congrFun ((hsource i x).trans hx.symm) ⟨j, by simp [kept, hj]⟩) e
  let m := r + p
  let A : ℝ := ((r + 1) : ℕ)
  have hfiber (i : I) (z : Y i) :
      (Nat.card {y // project i y = z} : ℝ) ≤ A * (1 + (edgeCount z.1.1 : ℝ)) ^ m := by
    let L := {j : I // j ≠ i ∧ j ≠ special}
    let Yz := {y // project i y = z}
    let src : Yz → T := fun y => source i y.1
    have htarget (y : Yz) : J (src y) i = z.1 := congrArg Subtype.val y.2
    let chain : Yz → L → Set (Sym2 V) := fun y j => X (src y) j.1
    have hrec : Function.Injective chain := by
      intro y y' hchain
      apply Subtype.ext
      apply Subtype.ext
      rw [← hsource i y.1, ← hsource i y'.1]
      funext j e
      have hji : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
      have hXeq : X (src y) j.1 = X (src y') j.1 := by
        by_cases hj : j.1 = special
        · have hres (a : Yz) :
              X (src a) j.1 = z.1.1.sub.edgeSet \ ⋃ l : L, chain a l := by
            ext e'
            rw [Set.mem_sdiff, Set.mem_iUnion, ← htarget a, hcomp]
            constructor
            · intro he'
              refine ⟨Set.mem_iUnion.mpr ⟨⟨j, hji⟩, he'⟩, ?_⟩
              rintro ⟨l, hl⟩
              have hne : j.1 ≠ l.1 := fun h => l.2.2 (h.symm.trans hj)
              exact (Set.disjoint_left.mp (hXdisj _ hne)) he' hl
            · rintro ⟨he', hnot⟩
              obtain ⟨l, hl⟩ := Set.mem_iUnion.mp he'
              by_cases hl' : l.1 = special
              · simpa [hj, hl'] using hl
              · exact (hnot ⟨⟨l.1, l.2, hl'⟩, hl⟩).elim
          rw [hres y, hres y', hchain]
        · exact congrFun hchain ⟨j, hji, hj⟩
      by_cases he : e ∈ X (src y) j.1
      · have he' : e ∈ X (src y') j.1 := hXeq ▸ he
        have hjmem (a : Yz) (ha : e ∈ X (src a) j.1) : e ∈ (J (src a) i).1.sub.edgeSet := by
          rw [hcomp]
          exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, ha⟩
        change coords (src y) j.1 e = coords (src y') j.1 e
        rw [show coords (src y) j.1 e = (src y).1.1.stamp e by simp [coords, he],
          show coords (src y') j.1 e = (src y').1.1.stamp e by simp [coords, he'],
          ((hJ (src y)).1 i).2 e (((J (src y) i).1.stamp_support e).mpr (hjmem y he)),
          ((hJ (src y')).1 i).2 e (((J (src y') i).1.stamp_support e).mpr (hjmem y' he')),
          htarget y, htarget y']
      · have he' : e ∉ X (src y') j.1 := hXeq ▸ he
        change coords (src y) j.1 e = coords (src y') j.1 e
        simp [coords, he, he']
    have hb := records z.1 r hr (fun y : Yz => marks (src y)) chain
      (fun y => by rw [← htarget y]; exact hMarks _ _)
      (fun y j => hXne _ _) (fun y j e he => by
        rw [← htarget y]
        refine ⟨?_, hClass _ _ _ j.2.1 j.2.2 _ he⟩
        rw [hcomp]
        exact Set.mem_iUnion.mpr ⟨⟨j.1, j.2.1⟩, he⟩) hrec
    have hL : Fintype.card L ≤ p := choose_positions i special hcard
    have hb' : Nat.card Yz ≤ (r + 1) * (edgeCount z.1.1 + 1) ^ m :=
      hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left hL _)))
    dsimp only [A]
    exact_mod_cast (show Nat.card Yz ≤ (r + 1) *
      (1 + edgeCount z.1.1) ^ m by simpa only [Nat.add_comm 1] using hb')
  have hcover : ∀ k : I, (Finset.univ.filter fun j => k ∈ kept j).card = p := by
    intro k
    rw [show Finset.univ.filter (fun j => k ∈ kept j) = Finset.univ.erase k by
      ext j; simp [kept, ne_comm]]
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, hcard]
    omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hbound := weighted
    (fun _ : I => Sym2 V → Option S) kept p m p hp hp hcover ⟨coords, hstamp⟩ Valid Y project
    (fun _ z => (edgeCount z.1.1 : ℝ)) (fun _ z => W z.1) (fun _ _ => by positivity)
    (fun _ z => hW z.1) (fun H : T => W H.1) (fun H => hW H.1)
    (A := A) (lam := lam₀ / p) (by dsimp [A]; positivity) hD (div_nonneg hlam₀ hpR.le) hfiber
    (by
      rcases hcut with h | h
      · left
        rw [show 1 / ((p : ℝ) * D) = (1 / D) / p by ring]
        exact div_le_div_of_nonneg_right h hpR.le
      · exact Or.inr fun _ z hz => h z.1 hz)
    (fun H _ => ⟨H, rfl⟩)
    (by
      intro H
      have hw := deletion H.1 (J H) (X H) p hp hcard (hJ H)
        (hJedge H) (hXsub H) (hXdisj H) (hXcover H) lam₀ hlam₀ W hW hQ
      refine hw.trans_eq (Finset.prod_congr rfl ?_)
      intro i _
      have heq := hrecovery i ⟨fun j => coords H j.1, ⟨H, rfl⟩⟩ H rfl
      change Real.exp (-(lam₀ * (edgeCount (J H i).1 : ℝ) / ↑p)) * W (J H i) =
        Real.exp (-(lam₀ / ↑p) * (edgeCount (project i _).1.1 : ℝ)) * W (project i _).1
      rw [heq]
      congr 2
      ring)
  have hrankSum (i : I) : (∑ z : Y i, W z.1) = rankSum F W (jRank i) := by
    rw [rankSum_def, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun x => by simp) W).symm
  obtain ⟨B, eq, nn, cost, lo, hi⟩ := hbound
  refine ⟨B, nn, ?_, ?_, ?_, lo, ?_⟩
  · intro i x hx
    have hnot : ¬ Valid i x := hx
    simp only [eq,dite_eq_right hnot]
  · intro i H
    have v : Valid i (fun j => coords H j.1) := ⟨H, rfl⟩
    have e := hrecovery i ⟨_, v⟩ H rfl
    change B i (fun j => coords H j.1) = _
    simp only [eq,dite_eq_left v,e]
    congr 2
    ring
  · intro i
    rw [← hrankSum]
    exact cost i
  · simp_rw [← hrankSum]
    exact hi

end
end CoulombR12.ProjectionDetails
