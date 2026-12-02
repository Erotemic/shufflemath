module

public import Shufflemath.FiniteDeck.BlockPartition
public import Shufflemath.FiniteDeck.Piles
public import Shufflemath.FiniteDeck.MultiPileOrbit
public import Shufflemath.FiniteDeck.AllocationProjection
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

open Classical

/-!
# Local per-block embeddings on the block partition

The single-pile local-shuffle embedding for the arbitrary-partition
`blockCap` machinery (`BlockPartition.lean`): given a pile index `i` and a
permutation `σ` of the `n i` cards in pile `i`, build the `Deck N` that relabels
pile `i`'s positions by `σ` and fixes every other pile.

* `blockPos` — the position of the `j`-th card in pile `i`: `prefixCap i + j`.
* `blockEnumeration` — the canonical identification `Fin (n i) ≃ ↥(blockCap i)`.
* `embedOneFamily` / `embedOneDeck` — the transported single-block equivary family
  glued by `glueBlocks`.
* `embedOneDeck_imagePile` — the embedding preserves every pile's image.
* `embedOneDeck_preservesAllocation` — conjugating a deck by the embedding leaves
  the observed allocation invariant.
* `embedOneDeck_id` — the identity permutation embeds as the identity.
* `embedOneDeck_eval` — the pointwise evaluation: on `x ∈ blockCap i`, the
  embedded deck sends `x` to the enumerated position of `σ (symm ⟨x, hx⟩)`.
-/

/-- The position of the `j`-th position in pile `i` within the deck: the
`prefixCap` offset plus the local index. -/
noncomputable def blockPos (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (j : Fin (n i)) : Fin N := by
  have hjr : j.val < n i := j.isLt
  have hN : prefixCap p n i + n i ≤ N := prefixCap_le_total N p n hsum i
  exact ⟨prefixCap p n i + j.val, by omega⟩

/-- The canonical ordered enumeration of pile `i`'s block: position `j` of the
pile maps to the deck position `prefixCap i + j`. -/
noncomputable def blockEnumeration (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) : Fin (n i) ≃ {x : Fin N // x ∈ blockCap N p n i} := by
  have hN : prefixCap p n i + n i ≤ N := prefixCap_le_total N p n hsum i
  apply Equiv.ofBijective (fun (j : Fin (n i)) =>
    (show {x : Fin N // x ∈ blockCap N p n i} from
      have hjr : j.val < n i := j.isLt
      have hN2 : prefixCap p n i + j.val < N := by omega
      ⟨blockPos N p n hsum i j,
        by rw [memBlockCap_iff]; show prefixCap p n i ≤ prefixCap p n i + j.val ∧ prefixCap p n i + j.val < prefixCap p n i + n i; exact ⟨by omega, by omega⟩⟩))
  constructor
  · intro j k h
    have hv2 := congrArg Subtype.val h
    have hfin := congrArg Fin.val hv2
    simp only [blockPos] at hfin
    have : j.val = k.val := by omega
    exact Fin.ext this
  · intro x
    have hmem : x.val ∈ blockCap N p n i := x.property
    rw [memBlockCap_iff] at hmem
    refine ⟨⟨x.val - prefixCap p n i, by omega⟩, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    show prefixCap p n i + (x.val - prefixCap p n i) = x.val
    omega

/-- The single-pile embedding family: at pile `i`, the equiv built by transporting
`σ` through the block enumeration (`(blockEnumeration).symm` to local index, `σ`,
back through `blockEnumeration`), identity on every other pile.  The `j = i` case
is written via `Equiv.cast` transport along the equality `j = i`. -/
noncomputable def embedOneFamily (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (j : Fin p) :
    {x : Fin N // x ∈ blockCap N p n j} ≃ {x : Fin N // x ∈ blockCap N p n j} := by
  let transported : ↥(blockCap N p n i) ≃ ↥(blockCap N p n i) :=
    (Equiv.trans ((blockEnumeration N p n hsum i).symm) σ).trans (blockEnumeration N p n hsum i)
  if h : j = i then
    let cast : {x : Fin N // x ∈ blockCap N p n j} ≃ {x : Fin N // x ∈ blockCap N p n i} :=
      Equiv.cast (congrArg (fun k => {x : Fin N // x ∈ blockCap N p n k}) h)
    exact Equiv.trans cast (Equiv.trans transported (Equiv.trans cast.symm (Equiv.refl _)))
  else
    exact Equiv.refl _

/-- The single-pile embedding deck: the `σ`-relabel of pile `i`'s positions,
fixed on every other pile. -/
noncomputable def embedOneDeck (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) : Deck N :=
  glueBlocks (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => embedOneFamily N p n hsum i σ j)

/-- The embedding preserves every pile: each `blockCap` image equals the block. -/
theorem embedOneDeck_imagePile (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (j : Fin p) :
    (blockCap N p n j).image (embedOneDeck N p n hsum i σ) = blockCap N p n j := by
  classical
  unfold embedOneDeck
  exact glueBlocks_imagePile (blockCap N p n) (blockIsPartition N p n hsum) j _

/-- The embedding leaves the observed allocation invariant: conjugating a deck by
the embedded deck preserves its observation. -/
theorem embedOneDeck_preservesAllocation (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (d : Deck N) :
    obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)
      (Equiv.trans (embedOneDeck N p n hsum i σ) d) =
      obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d := by
  classical
  have hiff : obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)
      (Equiv.trans (embedOneDeck N p n hsum i σ) d) = obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d ↔
    ∀ j, (blockCap N p n j).image (Equiv.trans (embedOneDeck N p n hsum i σ) d) =
      pileCard (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d) j :=
    obsAlloc_eq_iff (blockCap N p n) (blockIsPartition N p n hsum)
      (Equiv.trans (embedOneDeck N p n hsum i σ) d)
      (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d)
  apply hiff.mpr
  intro j
  rw [obsAlloc_pileCard (blockCap N p n) (blockIsPartition N p n hsum) d j]
  have hfun : (fun x : Fin N => d ((embedOneDeck N p n hsum i σ) x)) =
      (d ∘ embedOneDeck N p n hsum i σ) := by
    funext x
    rfl
  change (blockCap N p n j).image (fun x => d ((embedOneDeck N p n hsum i σ) x)) =
    (blockCap N p n j).image d
  rw [hfun, ← Finset.image_image, embedOneDeck_imagePile N p n hsum i σ j]

/-- The identity permutation on pile `i` embeds as the identity deck. -/
theorem embedOneDeck_id (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N) (i : Fin p) :
    embedOneDeck N p n hsum i (Equiv.refl _) = Equiv.refl (Fin N) := by
  apply Equiv.ext
  intro x
  obtain ⟨j, hxj⟩ := (blockIsPartition N p n hsum).1 x
  have happly := glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => embedOneFamily N p n hsum i (Equiv.refl _) j) j x hxj
  unfold embedOneDeck
  rw [happly]
  by_cases hj : j = i
  · subst hj
    unfold embedOneFamily
    simp
  · unfold embedOneFamily
    simp

/-- Any equiv on a subsingleton is the identity (all elements are equal). -/
theorem equiv_singleton_is_refl {α : Type*} [Subsingleton α] (e : Equiv.Perm α) :
    e = Equiv.refl α := by
  apply Equiv.ext
  intro x
  exact Subsingleton.elim _ _

/-- A Finset with one element has a subsingleton subtype. -/
theorem subsingleton_card_one {α : Type*} {s : Finset α} (h : s.card = 1) : Subsingleton ↥s := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  rw [ha] at hx hy
  simp only [Finset.mem_singleton] at hx hy
  exact Subtype.ext (hx.trans hy.symm)

/-- **Zero-count pile**: the embedding through a pile with zero elements is the
identity deck (the pile is empty, so no position lives in it). -/
theorem embedOneDeck_zero (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (hi : n i = 0) :
    embedOneDeck N p n hsum i σ = Equiv.refl (Fin N) := by
  apply Equiv.ext
  intro x
  have hx : x ∉ blockCap N p n i := by
    intro hxmem
    rw [memBlockCap_iff] at hxmem
    rw [hi] at hxmem
    omega
  obtain ⟨j, hxj⟩ := (blockIsPartition N p n hsum).1 x
  have happly := glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => embedOneFamily N p n hsum i σ j) j x hxj
  unfold embedOneDeck
  rw [happly]
  by_cases hj : j = i
  · subst hj
    exact absurd hxj hx
  · unfold embedOneFamily
    simp [hj]

/-- **One-count pile**: the embedding through a pile with exactly one element
is the identity deck — the transported equiv on the single-element block is the
identity on that block. -/
theorem embedOneDeck_one (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (hi : n i = 1) :
    embedOneDeck N p n hsum i σ = Equiv.refl (Fin N) := by
  apply Equiv.ext
  intro x
  obtain ⟨j, hxj⟩ := (blockIsPartition N p n hsum).1 x
  have happly := glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => embedOneFamily N p n hsum i σ j) j x hxj
  unfold embedOneDeck
  rw [happly]
  by_cases hj : j = i
  · subst hj
    have hcard : (blockCap N p n j).card = 1 := by
      rw [blockCap_card N p n hsum j]
      rw [hi]
    have hsub : Subsingleton ↥(blockCap N p n j) := subsingleton_card_one hcard
    have hr : embedOneFamily N p n hsum j σ j = Equiv.refl (↥(blockCap N p n j)) := by
      unfold embedOneFamily
      have _ : Subsingleton ↥(blockCap N p n j) := hsub
      exact equiv_singleton_is_refl (embedOneFamily N p n hsum j σ j)
    rw [hr]
    simp
  · unfold embedOneFamily
    simp [hj]

/-- **Eval on membership**: the embedding evaluates through the gluing on every
position — the deck is the local family's value on the owning block. -/
theorem embedOneDeck_mem (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (x : Fin N) (j : Fin p)
    (hx : x ∈ blockCap N p n j) :
    embedOneDeck N p n hsum i σ x = (embedOneFamily N p n hsum i σ j ⟨x, hx⟩).val :=
  glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => embedOneFamily N p n hsum i σ j) j x hx

/-- **Pointwise evaluation on pile `i`**: for `x ∈ blockCap i`, the embedded deck
sends `x` to the enumerated position of `σ (symm ⟨x, hx⟩)`. -/
theorem embedOneDeck_eval (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (x : Fin N) (j : Fin p)
    (hx : x ∈ blockCap N p n j) (h : j = i) :
    embedOneDeck N p n hsum i σ x =
      (blockEnumeration N p n hsum i
        (σ ((blockEnumeration N p n hsum i).symm ⟨x, by rw [← h]; exact hx⟩))).val := by
  have happly := glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => embedOneFamily N p n hsum i σ j) j x hx
  unfold embedOneDeck
  rw [happly]
  cases h
  unfold embedOneFamily
  simp

/-- **Injectivity of the embedding in σ**: two per-pile permutations that
produce the same embedded deck must be equal. -/
theorem embedOneDeck_injective_perm (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ1 σ2 : Equiv.Perm (Fin (n i)))
    (h : embedOneDeck N p n hsum i σ1 = embedOneDeck N p n hsum i σ2) :
    σ1 = σ2 := by
  apply Equiv.ext
  intro y
  have hx : (blockEnumeration N p n hsum i y).val ∈ blockCap N p n i :=
    (blockEnumeration N p n hsum i y).property
  have h1 : embedOneDeck N p n hsum i σ1 (blockEnumeration N p n hsum i y).val =
      (blockEnumeration N p n hsum i (σ1 y)).val := by
    have heval := embedOneDeck_eval N p n hsum i σ1 (blockEnumeration N p n hsum i y).val i hx (rfl)
    have hsymm : (blockEnumeration N p n hsum i).symm
        ⟨(blockEnumeration N p n hsum i y).val, hx⟩ = y :=
      Equiv.symm_apply_apply (blockEnumeration N p n hsum i) y
    rw [hsymm] at heval
    exact heval
  have h2 : embedOneDeck N p n hsum i σ2 (blockEnumeration N p n hsum i y).val =
      (blockEnumeration N p n hsum i (σ2 y)).val := by
    have heval := embedOneDeck_eval N p n hsum i σ2 (blockEnumeration N p n hsum i y).val i hx (rfl)
    have hsymm : (blockEnumeration N p n hsum i).symm
        ⟨(blockEnumeration N p n hsum i y).val, hx⟩ = y :=
      Equiv.symm_apply_apply (blockEnumeration N p n hsum i) y
    rw [hsymm] at heval
    exact heval
  have heq : embedOneDeck N p n hsum i σ1 (blockEnumeration N p n hsum i y).val =
             embedOneDeck N p n hsum i σ2 (blockEnumeration N p n hsum i y).val := by
    rw [h]
  rw [h1, h2] at heq
  have heq_sub : (blockEnumeration N p n hsum i (σ1 y)) = (blockEnumeration N p n hsum i (σ2 y)) :=
    Subtype.ext heq
  have hinj : Function.Injective (blockEnumeration N p n hsum i) :=
    Equiv.injective _
  exact hinj heq_sub

end FiniteDeck
end Shufflemath
