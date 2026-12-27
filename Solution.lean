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

/- Q21 §§2–3, exact finite-real-set definitions and the actual free
   point/distinct-distance and overlap-accounting inequalities. -/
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

theorem mem_sumset (B : Finset ℝ) (s : ℝ) :
    s ∈ sumset B ↔ ∃ b c, b ∈ B ∧ c ∈ B ∧ b+c=s := by
  classical
  rw [sumset,mem_image]
  constructor
  · rintro ⟨⟨b,c⟩,h,he⟩
    exact ⟨b,c,(mem_product.mp h).1,(mem_product.mp h).2,he⟩
  · rintro ⟨b,c,hb,hc,he⟩
    exact ⟨(b,c),mk_mem_product hb hc,he⟩

theorem mem_posdiff (B : Finset ℝ) (d : ℝ) :
    d ∈ posdiff B ↔ ∃ b c, b ∈ B ∧ c ∈ B ∧ c < b ∧ b-c=d := by
  classical
  rw [posdiff,mem_image]
  constructor
  · rintro ⟨⟨b,c⟩,h,he⟩
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    exact ⟨b,c,(mem_product.mp hm).1,(mem_product.mp hm).2,hl,he⟩
  · rintro ⟨b,c,hb,hc,hl,he⟩
    exact ⟨(b,c),mem_filter.mpr ⟨mk_mem_product hb hc,hl⟩,he⟩

theorem mem_plus (B : Finset ℝ) (u s : ℝ) :
    s ∈ plus B u ↔ ∃ b ∈ B, u+b=s := by classical simp [plus,mem_image]

theorem mem_distances (B : Finset ℝ) (u d : ℝ) :
    d ∈ distances B u ↔ ∃ b ∈ B, |u-b|=d := by classical simp [distances,mem_image]

theorem free_iff_zero (B : Finset ℝ) (u : ℝ) :
    Free B u ↔ oldSlots B u=0 := by
  classical
  unfold Free oldSlots
  constructor
  · rintro ⟨hf,hu⟩
    have h : plus B u ∩ sumset B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hp,hS⟩ := mem_inter.mp hs
      obtain ⟨b,hb,he⟩ := (mem_plus B u s).mp hp
      exact hf b hb (he ▸ hS)
    simp [h,hu]
  · intro h
    have hc : ((plus B u) ∩ sumset B).card=0 := by omega
    have hno : 2*u ∉ sumset B := by
      intro hm
      rw [if_pos hm] at h
      omega
    refine ⟨?_,hno⟩
    intro b hb hm
    have hp : u+b ∈ plus B u := (mem_plus B u _).mpr ⟨b,hb,rfl⟩
    have hi := mem_inter.mpr ⟨hp,hm⟩
    rw [card_eq_zero] at hc
    rw [hc] at hi
    exact notMem_empty _ hi

/-- The candidate list is exact, not merely a superset of anchors. -/
theorem candidate_iff (B : Finset ℝ) (u : ℝ) :
    u ∈ candidates B ↔ u ∉ B ∧ 0 < oldSlots B u := by
  classical
  rw [candidates,mem_sdiff,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨hs,hu⟩
    refine ⟨hu,?_⟩
    by_contra hn
    have hfree := (free_iff_zero B u).mpr (by omega)
    rcases hs with ⟨⟨s,b⟩,h,he⟩|⟨s,hs,he⟩
    · obtain ⟨hs,hb⟩ := mem_product.mp h
      apply hfree.1 b hb
      have he' : u+b=s := by linarith
      rwa [he']
    · apply hfree.2
      have he' : 2*u=s := by linarith
      rwa [he']
  · rintro ⟨hu,hpos⟩
    refine ⟨?_,hu⟩
    by_cases h2 : 2*u ∈ sumset B
    · right
      exact ⟨2*u,h2,by linarith⟩
    · left
      have hce : ((plus B u) ∩ sumset B).card≠0 := by
        unfold oldSlots at hpos
        rw [if_neg h2] at hpos
        omega
      obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0 < ((plus B u)∩sumset B).card)
      obtain ⟨hp,hsS⟩ := mem_inter.mp hs
      obtain ⟨b,hb,he⟩ := (mem_plus B u s).mp hp
      exact ⟨(s,b),mk_mem_product hsS hb,by change s-b=u; linarith⟩

/-- Free point creates no old positive distance: an equality of
    absolute values would put one of its translated-core sums in S. -/
theorem free_disjoint (B : Finset ℝ) (u : ℝ) (hf : Free B u) :
    Disjoint (distances B u) (posdiff B) := by
  classical
  rw [Finset.disjoint_left]
  intro d hd he
  obtain ⟨x,hx,hd'⟩ := (mem_distances B u d).mp hd
  obtain ⟨b,c,hb,hc,hlt,he'⟩ := (mem_posdiff B d).mp he
  have habs : |u-x|=|b-c| := by rw [hd',abs_of_pos (sub_pos.mpr hlt),he']
  rcases abs_eq_abs.mp habs with h|h
  · apply hf.1 c hc
    exact (mem_sumset B _).mpr ⟨x,b,hx,hb,by linarith⟩
  · apply hf.1 b hb
    exact (mem_sumset B _).mpr ⟨x,c,hx,hc,by linarith⟩

/-- Free point's new distances are all distinct: a distinct midpoint
    collision would put 2u in the old sumset. -/
theorem free_distance_injective (B : Finset ℝ) (u : ℝ) (hf : Free B u) :
    Set.InjOn (fun b : ℝ => |u-b|) (B : Set ℝ) := by
  intro b hb c hc he
  rcases abs_eq_abs.mp he with h|h
  · linarith
  · exact False.elim (hf.2 ((mem_sumset B _).mpr ⟨b,c,hb,hc,by linarith⟩))

theorem free_newdist_card (B : Finset ℝ) (u : ℝ) (hf : Free B u) :
    (newdist B u).card=B.card := by
  classical
  have heq : newdist B u=distances B u := by
    unfold newdist
    ext d
    rw [mem_sdiff]
    exact ⟨fun h => h.1,fun hd => ⟨hd,(Finset.disjoint_left.mp (free_disjoint B u hf)) hd⟩⟩
  rw [heq,distances]
  exact card_image_iff.mpr (free_distance_injective B u hf)

/-- Actual equal-sum collisions with x+B, and opposite-sign pairs. -/
noncomputable def overlapSums (B : Finset ℝ) (x u : ℝ) : Finset ℝ := by
  classical exact plus B x ∩ plus B u

noncomputable def oppositePairs (B : Finset ℝ) (x u : ℝ) : Finset (ℝ×ℝ) := by
  classical exact (B ×ˢ B).filter (fun q => q.1+q.2=x+u)

/-- Every common absolute distance belongs to the image of an
    equal-sign collision or that of an opposite-sign ordered pair. -/
theorem overlap_cover (B : Finset ℝ) (x u d : ℝ)
    (hx : d ∈ newdist B x) (hu : d ∈ newdist B u) :
    d ∈ (overlapSums B x u).image (fun s => |x+u-s|) ∪
      (oppositePairs B x u).image (fun q => |x-q.1|) := by
  classical
  have ⟨b,hb,hbd⟩ := (mem_distances B x d).mp (mem_sdiff.mp hx).1
  have ⟨c,hc,hcd⟩ := (mem_distances B u d).mp (mem_sdiff.mp hu).1
  have heq : |x-b|=|u-c| := hbd.trans hcd.symm
  rcases abs_eq_abs.mp heq with h|h
  · apply mem_union.mpr
    left
    apply mem_image.mpr
    refine ⟨u+b,?_,?_⟩
    · unfold overlapSums
      exact mem_inter.mpr ⟨(mem_plus B x _).mpr ⟨c,hc,by linarith⟩,
        (mem_plus B u _).mpr ⟨b,hb,rfl⟩⟩
    · rwa [show x+u-(u+b)=x-b by linarith]
  · apply mem_union.mpr
    right
    apply mem_image.mpr
    refine ⟨(b,c),?_,hbd⟩
    unfold oppositePairs
    exact mem_filter.mpr ⟨mk_mem_product hb hc,by change b+c=x+u; linarith⟩

/-- The exact §3 overlap inequality d_u ≤ e_u+g_u+s_u,
    with all four quantities defined as cardinalities of actual real sets. -/
theorem overlap_bound (B : Finset ℝ) (x u : ℝ) :
    (newdist B u).card ≤ ((newdist B u) \ (newdist B x)).card +
      (overlapSums B x u).card + (oppositePairs B x u).card := by
  classical
  let E := newdist B u \ newdist B x
  let G := (overlapSums B x u).image (fun s => |x+u-s|)
  let S := (oppositePairs B x u).image (fun q => |x-q.1|)
  have hsub : newdist B u ⊆ E ∪ G ∪ S := by
    intro d hd
    by_cases hx : d ∈ newdist B x
    · rcases mem_union.mp (overlap_cover B x u d hx hd) with hG|hS
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hG)))
      · exact mem_union.mpr (Or.inr hS)
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hd,hx⟩))))
  have h1 := card_le_card hsub
  have h2 := card_union_le (E ∪ G) S
  have h3 := card_union_le E G
  have h4 : G.card≤(overlapSums B x u).card := card_image_le
  have h5 : S.card≤(oppositePairs B x u).card := card_image_le
  dsimp [E] at *
  omega

#print axioms candidate_iff
#print axioms free_newdist_card
#print axioms overlap_cover
#print axioms overlap_bound
end Q21

namespace Q21
open Finset

noncomputable def addedSums (B : Finset ℝ) (u : ℝ) : Finset ℝ := by
  classical exact (insert (2*u) (plus B u)) \ sumset B

/-- The old slot count subtracts exactly h from k+1 potential sums
    for a single exceptional point, even with arbitrary real values. -/
theorem added_card (B : Finset ℝ) (u : ℝ) (hu : u∉B) :
    (addedSums B u).card+oldSlots B u=B.card+1 := by
  classical
  have hu' : 2*u ∉ plus B u := by
    intro h
    obtain ⟨b,hb,he⟩ := (mem_plus B u _).mp h
    have eq : b=u := by linarith
    exact hu (eq ▸ hb)
  have hp : (plus B u).card=B.card := by
    unfold plus
    apply card_image_of_injective
    intro b c h
    linarith
  have hpc := card_insert_of_notMem hu'
  have hcard := card_sdiff_add_card_inter (insert (2*u) (plus B u)) (sumset B)
  unfold addedSums oldSlots
  by_cases hmem : 2*u ∈ sumset B
  · have hi : 2*u ∉ plus B u ∩ sumset B := fun h => hu' (mem_inter.mp h).1
    rw [insert_inter_of_mem hmem,card_insert_of_notMem hi] at hcard
    simp only [if_pos hmem]
    omega
  · rw [insert_inter_of_notMem hmem] at hcard
    simp only [if_neg hmem]
    omega

theorem added_pair (B : Finset ℝ) (u b : ℝ) (hb : b∈B) (hn : u+b∉sumset B) :
    u+b ∈ addedSums B u := by
  classical
  exact mem_sdiff.mpr ⟨mem_insert_of_mem ((mem_plus B u _).mpr ⟨b,hb,rfl⟩),hn⟩

theorem added_double (B : Finset ℝ) (u : ℝ) (hn : u+u∉sumset B) :
    u+u ∈ addedSums B u := by
  classical
  rw [← two_mul] at hn ⊢
  exact mem_sdiff.mpr ⟨mem_insert_self _ _,hn⟩

noncomputable def extended (B : Finset ℝ) (x y z : ℝ) : Finset ℝ := by
  classical exact insert x (insert y (insert z B))

noncomputable def crossSums (x y z : ℝ) : Finset ℝ := by
  classical exact {x+y,x+z,y+z}

theorem cross_card (x y z : ℝ) : (crossSums x y z).card≤3 := by
  classical
  unfold crossSums
  have h1 := card_insert_le (x+y) ({x+z,y+z}:Finset ℝ)
  have h2 := card_insert_le (x+z) ({y+z}:Finset ℝ)
  simp only [card_singleton] at h2
  omega

/-- Actual distinct-sum bound, accounting for every unordered slot. -/
theorem actual_sum_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) :
    (sumset (extended B x y z)).card+oldSlots B x+oldSlots B y+oldSlots B z ≤
      (sumset B).card+3*B.card+6 := by
  classical
  let X := addedSums B x
  let Y := addedSums B y
  let Z := addedSums B z
  let C := crossSums x y z
  let W := sumset B ∪ X ∪ Y ∪ Z ∪ C
  have putS (s : ℝ) (hs : s∈sumset B) : s∈W := by dsimp [W]; simp [hs]
  have putX (s : ℝ) (hs : s∈X) : s∈W := by dsimp [W]; simp [hs]
  have putY (s : ℝ) (hs : s∈Y) : s∈W := by dsimp [W]; simp [hs]
  have putZ (s : ℝ) (hs : s∈Z) : s∈W := by dsimp [W]; simp [hs]
  have putC (s : ℝ) (hs : s∈C) : s∈W := by dsimp [W]; simp [hs]
  have hsub : sumset (extended B x y z) ⊆ W := by
    intro s hs
    by_cases hS : s∈sumset B
    · exact putS s hS
    obtain ⟨b,c,hb,hc,he⟩ := (mem_sumset _ s).mp hs
    subst s
    simp only [extended,mem_insert] at hb hc
    rcases hb with hbx|hby|hbz|hb <;> rcases hc with hcx|hcy|hcz|hc
    · subst b; subst c; exact putX _ (added_double B x hS)
    · subst b; subst c; exact putC _ (by simp [C,crossSums])
    · subst b; subst c; exact putC _ (by simp [C,crossSums])
    · subst b; exact putX _ (added_pair B x c hc hS)
    · subst b; subst c; exact putC _ (by rw [add_comm]; simp [C,crossSums])
    · subst b; subst c; exact putY _ (added_double B y hS)
    · subst b; subst c; exact putC _ (by simp [C,crossSums])
    · subst b; exact putY _ (added_pair B y c hc hS)
    · subst b; subst c; exact putC _ (by rw [add_comm]; simp [C,crossSums])
    · subst b; subst c; exact putC _ (by rw [add_comm]; simp [C,crossSums])
    · subst b; subst c; exact putZ _ (added_double B z hS)
    · subst b; exact putZ _ (added_pair B z c hc hS)
    · subst c; rw [add_comm] at hS ⊢; exact putX _ (added_pair B x b hb hS)
    · subst c; rw [add_comm] at hS ⊢; exact putY _ (added_pair B y b hb hS)
    · subst c; rw [add_comm] at hS ⊢; exact putZ _ (added_pair B z b hb hS)
    · exact False.elim (hS ((mem_sumset B _).mpr ⟨b,c,hb,hc,rfl⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (sumset B ∪ X ∪ Y ∪ Z) C
  have h3 := card_union_le (sumset B ∪ X ∪ Y) Z
  have h4 := card_union_le (sumset B ∪ X) Y
  have h5 := card_union_le (sumset B) X
  have hX := added_card B x hx
  have hY := added_card B y hy
  have hZ := added_card B z hz
  have hC := cross_card x y z
  dsimp [W,X,Y,Z,C] at *
  omega

noncomputable def diffset (B : Finset ℝ) : Finset ℝ := by
  classical exact (B ×ˢ B).image (fun q => q.1-q.2)

theorem mem_diffset (B : Finset ℝ) (d : ℝ) :
    d∈diffset B ↔ ∃ b c, b∈B ∧ c∈B ∧ b-c=d := by
  classical
  rw [diffset,mem_image]
  constructor
  · rintro ⟨⟨b,c⟩,hm,he⟩
    exact ⟨b,c,(mem_product.mp hm).1,(mem_product.mp hm).2,he⟩
  · rintro ⟨b,c,hb,hc,he⟩
    exact ⟨(b,c),mk_mem_product hb hc,he⟩

theorem positive_mem (B : Finset ℝ) (d : ℝ) (hd : d∈posdiff B) : 0<d := by
  obtain ⟨b,c,hb,hc,hlt,he⟩ := (mem_posdiff B d).mp hd
  linarith

theorem posdiff_mono (A B : Finset ℝ) (h : B⊆A) : posdiff B ⊆ posdiff A := by
  intro d hd
  obtain ⟨b,c,hb,hc,hlt,he⟩ := (mem_posdiff B d).mp hd
  exact (mem_posdiff A d).mpr ⟨b,c,h hb,h hc,hlt,he⟩

theorem newdist_subset (A B : Finset ℝ) (u : ℝ) (h : B⊆A) (hu : u∈A) (hnot : u∉B) :
    newdist B u ⊆ posdiff A := by
  classical
  intro d hd
  obtain ⟨b,hb,he⟩ := (mem_distances B u d).mp (mem_sdiff.mp hd).1
  have hn : u≠b := by intro eq; exact hnot (eq ▸ hb)
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at he
    exact (mem_posdiff A d).mpr ⟨b,u,h hb,hu,hlt,by linarith⟩
  · rw [abs_of_pos (sub_pos.mpr hlt)] at he
    exact (mem_posdiff A d).mpr ⟨u,b,hu,h hb,hlt,he⟩

theorem signed_lower (A : Finset ℝ) (hA : A.Nonempty) :
    1+2*(posdiff A).card≤(diffset A).card := by
  classical
  let P := posdiff A
  let N := P.image (fun d => -d)
  have hN : N.card=P.card := by
    apply card_image_of_injective
    intro b c h; linarith
  have hdis : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro d hd hn
    obtain ⟨f,hf,he⟩ := mem_image.mp hn
    have h1 := positive_mem A d hd
    have h2 := positive_mem A f hf
    linarith
  have h0 : (0:ℝ)∉P ∪ N := by
    rw [mem_union]
    rintro (hP|hN)
    · have hp := positive_mem A 0 hP
      linarith
    · obtain ⟨d,hd,he⟩ := mem_image.mp hN
      have hp := positive_mem A d hd
      linarith
  have hs : insert 0 (P ∪ N) ⊆ diffset A := by
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · obtain ⟨b,hb⟩ := hA
      exact (mem_diffset A _).mpr ⟨b,b,hb,hb,by simp⟩
    · rcases mem_union.mp hd with hp|hn
      · obtain ⟨b,c,hb,hc,_,he⟩ := (mem_posdiff A d).mp hp
        exact (mem_diffset A d).mpr ⟨b,c,hb,hc,he⟩
      · obtain ⟨f,hf,he⟩ := mem_image.mp hn
        obtain ⟨b,c,hb,hc,_,he'⟩ := (mem_posdiff A f).mp hf
        exact (mem_diffset A d).mpr ⟨c,b,hc,hb,by linarith⟩
  have hc := card_le_card hs
  rw [card_insert_of_notMem h0,card_union_of_disjoint hdis,hN] at hc
  dsimp [P] at hc
  omega

noncomputable def unionNew (B : Finset ℝ) (x y z : ℝ) : Finset ℝ := by
  classical exact newdist B x ∪ newdist B y ∪ newdist B z

theorem actual_diff_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) :
    1+2*((posdiff B).card+(unionNew B x y z).card) ≤ (diffset (extended B x y z)).card := by
  classical
  let A := extended B x y z
  have hBA : B⊆A := by intro b hb; simp [A,extended,hb]
  have hxA : x∈A := by simp [A,extended]
  have hyA : y∈A := by simp [A,extended]
  have hzA : z∈A := by simp [A,extended]
  have hD : posdiff B ⊆ posdiff A := posdiff_mono A B hBA
  have hU : unionNew B x y z ⊆ posdiff A := by
    unfold unionNew
    exact union_subset (union_subset (newdist_subset A B x hBA hxA hx)
      (newdist_subset A B y hBA hyA hy)) (newdist_subset A B z hBA hzA hz)
  have hdis : Disjoint (posdiff B) (unionNew B x y z) := by
    rw [Finset.disjoint_left]
    intro d hd hU'
    unfold unionNew at hU'
    rcases mem_union.mp hU' with hxy|hzz
    · rcases mem_union.mp hxy with hxx|hyy
      · exact (mem_sdiff.mp hxx).2 hd
      · exact (mem_sdiff.mp hyy).2 hd
    · exact (mem_sdiff.mp hzz).2 hd
  have hsub := card_le_card (union_subset hD hU)
  rw [card_union_of_disjoint hdis] at hsub
  have hs := signed_lower A ⟨x,hxA⟩
  dsimp [A] at hs hsub
  omega

/-- The paper's exact necessary budget (1), using the actual finite real
    core and exceptional-point sets; strictness is accounted for in +5. -/
theorem actual_mstd_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card) :
    (oldSlots B x : ℤ)+(oldSlots B y : ℤ)+(oldSlots B z : ℤ)+
      2*((unionNew B x y z).card : ℤ) ≤
      3*(B.card : ℤ)+5-(1+2*((posdiff B).card : ℤ)-((sumset B).card : ℤ)) := by
  have hS := actual_sum_budget B x y z hx hy hz
  have hD := actual_diff_budget B x y z hx hy hz
  omega

#print axioms added_card
#print axioms actual_sum_budget
#print axioms actual_diff_budget
#print axioms actual_mstd_budget
end Q21

namespace Q21
open Finset

noncomputable def partnerAdded (B : Finset ℝ) (x u : ℝ) : Finset ℝ := by
  classical exact addedSums B u \ plus B x

noncomputable def crossNew (B : Finset ℝ) (x y z : ℝ) : Finset ℝ := by
  classical exact crossSums x y z \ sumset B

noncomputable def oldCross (B : Finset ℝ) (x u : ℝ) : ℕ := by
  classical exact if x+u ∈ sumset B then 1 else 0

/-- The indicator is precisely that the opposite-sign ordered-pair set
    is nonempty (the quantity s_u>0 used in the paper). -/
theorem oldCross_iff (B : Finset ℝ) (x u : ℝ) :
    oldCross B x u = if 0<(oppositePairs B x u).card then 1 else 0 := by
  classical
  have he : x+u∈sumset B ↔ 0<(oppositePairs B x u).card := by
    rw [card_pos]
    constructor
    · intro h
      obtain ⟨b,c,hb,hc,he⟩ := (mem_sumset B _).mp h
      exact ⟨(b,c),mem_filter.mpr ⟨mk_mem_product hb hc,he⟩⟩
    · rintro ⟨⟨b,c⟩,h⟩
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact (mem_sumset B _).mpr ⟨b,c,(mem_product.mp h1).1,(mem_product.mp h1).2,h2⟩
  unfold oldCross
  by_cases h : x+u∈sumset B
  · simp [h,he.mp h]
  · have hn : ¬0<(oppositePairs B x u).card := fun hp => h (he.mpr hp)
    simp [h,hn]

/-- Every partner's old-core sum slots and its x+B overlap charge
    are disjoint: the free point's translated sums are new relative to B+B. -/
theorem partner_card (B : Finset ℝ) (x u : ℝ) (hu : u∉B) (hf : Free B x) :
    (partnerAdded B x u).card+oldSlots B u+(overlapSums B x u).card ≤ B.card+1 := by
  classical
  have hsub : overlapSums B x u ⊆ addedSums B u ∩ plus B x := by
    intro s hs
    unfold overlapSums at hs
    obtain ⟨hx,hu'⟩ := mem_inter.mp hs
    have hno : s∉sumset B := by
      obtain ⟨b,hb,he⟩ := (mem_plus B x s).mp hx
      rw [← he]
      exact hf.1 b hb
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hu',hno⟩,hx⟩
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (addedSums B u) (plus B x)
  have h3 := added_card B u hu
  unfold partnerAdded
  omega

theorem cross_new_budget (B : Finset ℝ) (x y z : ℝ) :
    (crossNew B x y z).card+oldCross B x y+oldCross B x z≤3 := by
  classical
  unfold oldCross
  by_cases hy : x+y∈sumset B <;> by_cases hz : x+z∈sumset B
  · have hsub : crossNew B x y z ⊆ ({y+z}:Finset ℝ) := by
      intro s hs
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
      simp only [crossSums,mem_insert,mem_singleton] at h1
      rcases h1 with rfl|rfl|rfl
      · exact False.elim (h2 hy)
      · exact False.elim (h2 hz)
      · exact mem_singleton_self _
    have h := card_le_card hsub
    simp only [card_singleton] at h
    simp only [if_pos hy,if_pos hz]
    omega
  · have hsub : crossNew B x y z ⊆ ({x+z,y+z}:Finset ℝ) := by
      intro s hs
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
      simp only [crossSums,mem_insert,mem_singleton] at h1 ⊢
      rcases h1 with rfl|rfl|rfl
      · exact False.elim (h2 hy)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h1 := card_le_card hsub
    have h2 := card_insert_le (x+z) ({y+z}:Finset ℝ)
    simp only [card_singleton] at h2
    simp only [if_pos hy,if_neg hz]
    omega
  · have hsub : crossNew B x y z ⊆ ({x+y,y+z}:Finset ℝ) := by
      intro s hs
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
      simp only [crossSums,mem_insert,mem_singleton] at h1 ⊢
      rcases h1 with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact False.elim (h2 hz)
      · exact Or.inr rfl
    have h1 := card_le_card hsub
    have h2 := card_insert_le (x+y) ({y+z}:Finset ℝ)
    simp only [card_singleton] at h2
    simp only [if_neg hy,if_pos hz]
    omega
  · have h1 := card_le_card (sdiff_subset : crossNew B x y z ⊆ crossSums x y z)
    have h2 := cross_card x y z
    simp only [if_neg hy,if_neg hz]
    unfold crossNew
    omega

/-- Actual sum budget after counting x+B first; partner overlaps and
    the two cross slots are charged separately, as in manuscript (3). -/
theorem actual_free_sum_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hf : Free B x) :
    (sumset (extended B x y z)).card+oldSlots B y+oldSlots B z+
      (overlapSums B x y).card+(overlapSums B x z).card+
      oldCross B x y+oldCross B x z ≤
      (sumset B).card+3*B.card+6 := by
  classical
  let X := addedSums B x
  let Y := partnerAdded B x y
  let Z := partnerAdded B x z
  let C := crossNew B x y z
  let W := sumset B ∪ X ∪ Y ∪ Z ∪ C
  have putS (s : ℝ) (hs : s∈sumset B) : s∈W := by dsimp [W]; simp [hs]
  have putX (s : ℝ) (hs : s∈X) : s∈W := by dsimp [W]; simp [hs]
  have putY (s : ℝ) (hs : s∈addedSums B y) : s∈W := by
    by_cases hp : s∈plus B x
    · exact putX s (mem_sdiff.mpr ⟨mem_insert_of_mem hp,(mem_sdiff.mp hs).2⟩)
    · have hY : s∈Y := mem_sdiff.mpr ⟨hs,hp⟩
      dsimp [W]; simp [hY]
  have putZ (s : ℝ) (hs : s∈addedSums B z) : s∈W := by
    by_cases hp : s∈plus B x
    · exact putX s (mem_sdiff.mpr ⟨mem_insert_of_mem hp,(mem_sdiff.mp hs).2⟩)
    · have hZ : s∈Z := mem_sdiff.mpr ⟨hs,hp⟩
      dsimp [W]; simp [hZ]
  have putC (s : ℝ) (hs : s∈crossSums x y z) (hno : s∉sumset B) : s∈W := by
    have hC : s∈C := mem_sdiff.mpr ⟨hs,hno⟩
    dsimp [W]; simp [hC]
  have hsub : sumset (extended B x y z) ⊆ W := by
    intro s hs
    by_cases hS : s∈sumset B
    · exact putS s hS
    obtain ⟨b,c,hb,hc,he⟩ := (mem_sumset _ s).mp hs
    subst s
    simp only [extended,mem_insert] at hb hc
    rcases hb with hbx|hby|hbz|hb <;> rcases hc with hcx|hcy|hcz|hc
    · subst b; subst c; exact putX _ (added_double B x hS)
    · subst b; subst c; exact putC _ (by simp [crossSums]) hS
    · subst b; subst c; exact putC _ (by simp [crossSums]) hS
    · subst b; exact putX _ (added_pair B x c hc hS)
    · subst b; subst c; exact putC _ (by rw [add_comm]; simp [crossSums]) hS
    · subst b; subst c; exact putY _ (added_double B y hS)
    · subst b; subst c; exact putC _ (by simp [crossSums]) hS
    · subst b; exact putY _ (added_pair B y c hc hS)
    · subst b; subst c; exact putC _ (by rw [add_comm]; simp [crossSums]) hS
    · subst b; subst c; exact putC _ (by rw [add_comm]; simp [crossSums]) hS
    · subst b; subst c; exact putZ _ (added_double B z hS)
    · subst b; exact putZ _ (added_pair B z c hc hS)
    · subst c; rw [add_comm] at hS ⊢; exact putX _ (added_pair B x b hb hS)
    · subst c; rw [add_comm] at hS ⊢; exact putY _ (added_pair B y b hb hS)
    · subst c; rw [add_comm] at hS ⊢; exact putZ _ (added_pair B z b hb hS)
    · exact False.elim (hS ((mem_sumset B _).mpr ⟨b,c,hb,hc,rfl⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (sumset B ∪ X ∪ Y ∪ Z) C
  have h3 := card_union_le (sumset B ∪ X ∪ Y) Z
  have h4 := card_union_le (sumset B ∪ X) Y
  have h5 := card_union_le (sumset B) X
  have hX := added_card B x hx
  have hX0 := (free_iff_zero B x).mp hf
  have hY := partner_card B x y hy hf
  have hZ := partner_card B x z hz hf
  have hC := cross_new_budget B x y z
  dsimp [W,X,Y,Z,C] at *
  omega

noncomputable def beyondFree (B : Finset ℝ) (x y z : ℝ) : Finset ℝ := by
  classical exact unionNew B x y z \ newdist B x

theorem union_free_card (B : Finset ℝ) (x y z : ℝ) (hf : Free B x) :
    (unionNew B x y z).card=B.card+(beyondFree B x y z).card := by
  classical
  have hsub : newdist B x⊆unionNew B x y z := by
    intro d hd; unfold unionNew; simp [hd]
  have hcard := card_sdiff_of_subset hsub
  have hk := free_newdist_card B x hf
  have hle := card_le_card hsub
  unfold beyondFree
  omega

/-- Exact manuscript inequality (3), derived from actual finite real sets,
    not conditional on a presumed slot-accounting inequality. -/
theorem actual_free_mstd_budget (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hf : Free B x)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card) :
    (oldSlots B y : ℤ)+(oldSlots B z : ℤ)+
      ((overlapSums B x y).card : ℤ)+((overlapSums B x z).card : ℤ)+
      (oldCross B x y : ℤ)+(oldCross B x z : ℤ)+
      2*((beyondFree B x y z).card : ℤ) ≤
      (B.card : ℤ)+5-(1+2*((posdiff B).card : ℤ)-((sumset B).card : ℤ)) := by
  have hS := actual_free_sum_budget B x y z hx hy hz hf
  have hD := actual_diff_budget B x y z hx hy hz
  have hU := union_free_card B x y z hf
  omega

#print axioms oldCross_iff
#print axioms partner_card
#print axioms cross_new_budget
#print axioms actual_free_sum_budget
#print axioms actual_free_mstd_budget
end Q21

/- The following arithmetic consequences adapt previously archived Bounds
   and the manuscript's prior Fibonacci core inequalities. The hypotheses
   for these core inequalities are explicit; their Fibonacci derivation
   and the final exhaustive certificate are NOT formalized here. -/
namespace Q21
open Finset

noncomputable def delta (B : Finset ℝ) : ℤ :=
  1+2*((posdiff B).card : ℤ)-((sumset B).card : ℤ)

noncomputable def T (B : Finset ℝ) : ℤ := 3*(B.card : ℤ)+5-delta B
noncomputable def r (B : Finset ℝ) : ℤ := (B.card : ℤ)+5-delta B

theorem newdist_le_union (B : Finset ℝ) (x y z : ℝ) :
    (newdist B x).card≤(unionNew B x y z).card ∧
    (newdist B y).card≤(unionNew B x y z).card ∧
    (newdist B z).card≤(unionNew B x y z).card := by
  classical
  constructor
  · apply card_le_card
    intro d hd; unfold unionNew; simp [hd]
  · constructor
    · apply card_le_card
      intro d hd; unfold unionNew; simp [hd]
    · apply card_le_card
      intro d hd; unfold unionNew; simp [hd]

/-- Existence, not a condition required of every extra point. -/
theorem actual_one_cheap (B : Finset ℝ) (x y z : ℝ) (hx : x∉B) (hy : y∉B) (hz : z∉B)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card) :
    3*(oldSlots B x : ℤ)+2*((newdist B x).card : ℤ)≤T B ∨
    3*(oldSlots B y : ℤ)+2*((newdist B y).card : ℤ)≤T B ∨
    3*(oldSlots B z : ℤ)+2*((newdist B z).card : ℤ)≤T B := by
  have hb := actual_mstd_budget B x y z hx hy hz hwin
  obtain ⟨h1,h2,h3⟩ := newdist_le_union B x y z
  unfold T delta
  omega

/-- Unbounded large-core exclusion conditional only on the exact two
    prior/core-support inequalities used in Section 2, not a finite census. -/
theorem actual_large_exclusion (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hk : 11≤B.card)
    (hdelta : ((B.card : ℤ)-3)*((B.card : ℤ)-4)≤2*delta B)
    (hsx : B.card≤(newdist B x).card+3*oldSlots B x+1)
    (hsy : B.card≤(newdist B y).card+3*oldSlots B y+1)
    (hsz : B.card≤(newdist B z).card+3*oldSlots B z+1) :
    ¬ ((diffset (extended B x y z)).card < (sumset (extended B x y z)).card) := by
  intro hwin
  have hk' : (11:ℤ)≤B.card := by omega
  have hprod := mul_nonneg (show 0≤(B.card : ℤ)-11 by omega)
    (show 0≤(B.card : ℤ)-2 by omega)
  have hT : T B≤10 := by unfold T; nlinarith
  rcases actual_one_cheap B x y z hx hy hz hwin with hp|hp|hp <;> omega

def charge (h d : ℤ) : ℤ := h+max (if d>0 then 1 else 0) (d-3)

theorem partner_charge_bound (B : Finset ℝ) (x u : ℝ)
    (hcap : (oppositePairs B x u).card≤4) :
    charge (oldSlots B u) (newdist B u).card ≤
      (oldSlots B u : ℤ)+((overlapSums B x u).card : ℤ)+(oldCross B x u : ℤ)+
      (((newdist B u)\(newdist B x)).card : ℤ) := by
  have h := overlap_bound B x u
  rw [oldCross_iff]
  unfold charge
  split <;> split <;> omega

theorem minimum_charge (B : Finset ℝ) (u : ℝ) (hk : 7≤B.card)
    (hcover : B.card≤(newdist B u).card+4*oldSlots B u) :
    2≤charge (oldSlots B u) (newdist B u).card := by
  unfold charge
  split <;> omega

theorem partner_extras (B : Finset ℝ) (x y z : ℝ) :
    ((newdist B y)\(newdist B x)).card≤(beyondFree B x y z).card ∧
    ((newdist B z)\(newdist B x)).card≤(beyondFree B x y z).card := by
  classical
  constructor <;> apply card_le_card
  · intro d hd
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hd
    apply mem_sdiff.mpr
    exact ⟨by unfold unionNew; simp [hy],hx⟩
  · intro d hd
    obtain ⟨hz,hx⟩ := mem_sdiff.mp hd
    apply mem_sdiff.mpr
    exact ⟨by unfold unionNew; simp [hz],hx⟩

/-- Actual Equation (4): the two charge values are bounded by r;
    only the sum-representation cap s_u≤4 remains as a core hypothesis. -/
theorem actual_pair_charge (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hf : Free B x)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card)
    (hcapY : (oppositePairs B x y).card≤4) (hcapZ : (oppositePairs B x z).card≤4) :
    charge (oldSlots B y) (newdist B y).card +
      charge (oldSlots B z) (newdist B z).card ≤ r B := by
  have h := actual_free_mstd_budget B x y z hx hy hz hf hwin
  have hy' := partner_charge_bound B x y hcapY
  have hz' := partner_charge_bound B x z hcapZ
  obtain ⟨hEy,hEz⟩ := partner_extras B x y z
  unfold r delta
  omega

/-- Actual free-case reduction to k=7 and 4≤r≤6, conditional on the
    exact core deficit/support/representation bounds. -/
theorem actual_free_k7 (B : Finset ℝ) (x y z : ℝ)
    (hx : x∉B) (hy : y∉B) (hz : z∉B) (hf : Free B x) (hk : 7≤B.card)
    (hwin : (diffset (extended B x y z)).card < (sumset (extended B x y z)).card)
    (hdelta : ((B.card : ℤ)-3)*((B.card : ℤ)-4)≤2*delta B)
    (hsy : B.card≤(newdist B y).card+4*oldSlots B y)
    (hsz : B.card≤(newdist B z).card+4*oldSlots B z)
    (hcapY : (oppositePairs B x y).card≤4) (hcapZ : (oppositePairs B x z).card≤4) :
    B.card=7 ∧ 4≤r B ∧ r B≤6 := by
  have hp := actual_pair_charge B x y z hx hy hz hf hwin hcapY hcapZ
  have hy' := minimum_charge B y hk hsy
  have hz' := minimum_charge B z hk hsz
  have hrl : 4≤r B := by omega
  have hk7 : B.card=7 := by
    by_contra hn
    have hk8 : (8:ℤ)≤B.card := by omega
    have hprod := mul_nonneg (show 0≤(B.card : ℤ)-8 by omega)
      (show 0≤(B.card : ℤ)-1 by omega)
    have hru : r B≤3 := by unfold r; nlinarith
    omega
  refine ⟨hk7,hrl,?_⟩
  have hdelta6 : 6≤delta B := by rw [hk7] at hdelta; norm_num at hdelta; omega
  unfold r
  omega

#print axioms actual_one_cheap
#print axioms actual_large_exclusion
#print axioms actual_pair_charge
#print axioms actual_free_k7
end Q21
