module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Q21
open Finset

noncomputable def sumset (B : Finset ℝ) : Finset ℝ := by
  classical exact (B ×ˢ B).image (fun q => q.1+q.2)

noncomputable def posdiff (B : Finset ℝ) : Finset ℝ := by
  classical exact ((B ×ˢ B).filter (fun q => q.2<q.1)).image (fun q => q.1-q.2)

noncomputable def plus (B : Finset ℝ) (u : ℝ) : Finset ℝ := by
  classical exact B.image (fun b => u+b)

noncomputable def distances (B : Finset ℝ) (u : ℝ) : Finset ℝ := by
  classical exact B.image (fun b => |u-b|)

noncomputable def newdist (B : Finset ℝ) (u : ℝ) : Finset ℝ := by
  classical exact distances B u \ posdiff B

noncomputable def oldSlots (B : Finset ℝ) (u : ℝ) : ℕ := by
  classical exact ((plus B u) ∩ sumset B).card + if 2*u ∈ sumset B then 1 else 0

def Free (B : Finset ℝ) (u : ℝ) : Prop :=
  (∀ b ∈ B, u+b ∉ sumset B) ∧ 2*u ∉ sumset B

noncomputable def candidates (B : Finset ℝ) : Finset ℝ := by
  classical
  exact (((sumset B ×ˢ B).image (fun q => q.1-q.2)) ∪
    ((sumset B).image (fun s => s/2))) \ B

noncomputable def overlapSums (B : Finset ℝ) (x u : ℝ) : Finset ℝ := by
  classical exact plus B x ∩ plus B u

noncomputable def oppositePairs (B : Finset ℝ) (x u : ℝ) : Finset (ℝ×ℝ) := by
  classical exact (B ×ˢ B).filter (fun q => q.1+q.2=x+u)

noncomputable def addedSums (B : Finset ℝ) (u : ℝ) : Finset ℝ := by
  classical exact (insert (2*u) (plus B u)) \ sumset B

noncomputable def extended (B : Finset ℝ) (x y z : ℝ) : Finset ℝ := by
  classical exact insert x (insert y (insert z B))

noncomputable def crossSums (x y z : ℝ) : Finset ℝ := by
  classical exact {x+y,x+z,y+z}

noncomputable def diffset (B : Finset ℝ) : Finset ℝ := by
  classical exact (B ×ˢ B).image (fun q => q.1-q.2)

noncomputable def unionNew (B : Finset ℝ) (x y z : ℝ) : Finset ℝ := by
  classical exact newdist B x ∪ newdist B y ∪ newdist B z

noncomputable def partnerAdded (B : Finset ℝ) (x u : ℝ) : Finset ℝ := by
  classical exact addedSums B u \ plus B x

noncomputable def crossNew (B : Finset ℝ) (x y z : ℝ) : Finset ℝ := by
  classical exact crossSums x y z \ sumset B

noncomputable def oldCross (B : Finset ℝ) (x u : ℝ) : ℕ := by
  classical exact if x+u ∈ sumset B then 1 else 0

noncomputable def beyondFree (B : Finset ℝ) (x y z : ℝ) : Finset ℝ := by
  classical exact unionNew B x y z \ newdist B x

noncomputable def delta (B : Finset ℝ) : ℤ :=
  1+2*((posdiff B).card : ℤ)-((sumset B).card : ℤ)

noncomputable def T (B : Finset ℝ) : ℤ := 3*(B.card : ℤ)+5-delta B

noncomputable def r (B : Finset ℝ) : ℤ := (B.card : ℤ)+5-delta B

def charge (h d : ℤ) : ℤ := h+max (if d>0 then 1 else 0) (d-3)

theorem candidate_iff (B : Finset ℝ) (u : ℝ) :
    u ∈ candidates B ↔ u ∉ B ∧ 0 < oldSlots B u := by
  sorry

theorem free_newdist_card (B : Finset ℝ) (u : ℝ) (hf : Free B u) :
    (newdist B u).card=B.card := by
  sorry

theorem overlap_bound (B : Finset ℝ) (x u : ℝ) :
    (newdist B u).card ≤ ((newdist B u) \ (newdist B x)).card +
      (overlapSums B x u).card + (oppositePairs B x u).card := by
  sorry

theorem added_card (B : Finset ℝ) (u : ℝ) (hu : u∉B) :
    (addedSums B u).card+oldSlots B u=B.card+1 := by
  sorry

theorem actual_sum_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) :
    (sumset (extended B x y z)).card+oldSlots B x+oldSlots B y+oldSlots B z ≤
      (sumset B).card+3*B.card+6 := by
  sorry

theorem actual_diff_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) :
    1+2*((posdiff B).card+(unionNew B x y z).card) ≤ (diffset (extended B x y z)).card := by
  sorry

theorem actual_mstd_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card) :
    (oldSlots B x : ℤ)+(oldSlots B y : ℤ)+(oldSlots B z : ℤ)+
      2*((unionNew B x y z).card : ℤ) ≤
      3*(B.card : ℤ)+5-(1+2*((posdiff B).card : ℤ)-((sumset B).card : ℤ)) := by
  sorry

theorem oldCross_iff (B : Finset ℝ) (x u : ℝ) :
    oldCross B x u = if 0<(oppositePairs B x u).card then 1 else 0 := by
  sorry

theorem partner_card (B : Finset ℝ) (x u : ℝ) (hu : u∉B) (hf : Free B x) :
    (partnerAdded B x u).card+oldSlots B u+(overlapSums B x u).card ≤ B.card+1 := by
  sorry

theorem actual_free_mstd_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hf : Free B x)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card) :
    (oldSlots B y : ℤ)+(oldSlots B z : ℤ)+
      ((overlapSums B x y).card : ℤ)+((overlapSums B x z).card : ℤ)+
      (oldCross B x y : ℤ)+(oldCross B x z : ℤ)+
      2*((beyondFree B x y z).card : ℤ) ≤
      (B.card : ℤ)+5-(1+2*((posdiff B).card : ℤ)-((sumset B).card : ℤ)) := by
  sorry

theorem actual_one_cheap (B : Finset ℝ) (x y z : ℝ) (hx : x∉B) (hy : y∉B) (hz : z∉B)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card) :
    3*(oldSlots B x : ℤ)+2*((newdist B x).card : ℤ)≤T B ∨
    3*(oldSlots B y : ℤ)+2*((newdist B y).card : ℤ)≤T B ∨
    3*(oldSlots B z : ℤ)+2*((newdist B z).card : ℤ)≤T B := by
  sorry

theorem actual_large_exclusion (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hk : 11≤B.card)
    (hdelta : ((B.card : ℤ)-3)*((B.card : ℤ)-4)≤2*delta B)
    (hsx : B.card≤(newdist B x).card+3*oldSlots B x+1)
    (hsy : B.card≤(newdist B y).card+3*oldSlots B y+1)
    (hsz : B.card≤(newdist B z).card+3*oldSlots B z+1) :
    ¬ ((diffset (extended B x y z)).card < (sumset (extended B x y z)).card) := by
  sorry

theorem actual_pair_charge (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hf : Free B x)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card)
    (hcapY : (oppositePairs B x y).card≤4) (hcapZ : (oppositePairs B x z).card≤4) :
    charge (oldSlots B y) (newdist B y).card +
      charge (oldSlots B z) (newdist B z).card ≤ r B := by
  sorry

theorem actual_free_k7 (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hf : Free B x) (hk : 7≤B.card)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card)
    (hdelta : ((B.card : ℤ)-3)*((B.card : ℤ)-4)≤2*delta B)
    (hsy : B.card≤(newdist B y).card+4*oldSlots B y)
    (hsz : B.card≤(newdist B z).card+4*oldSlots B z)
    (hcapY : (oppositePairs B x y).card≤4) (hcapZ : (oppositePairs B x z).card≤4) :
    B.card=7 ∧ 4≤r B ∧ r B≤6 := by
  sorry

end Q21
