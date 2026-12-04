import Binary57.GoodPointSupport
import Binary57.PlaneFrequency
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def markSum : Word 6:=∑ i∈D.group 0,D.frequency i

theorem eval_parity (hr:Module.finrank F (radical C)=2) (y:Word 6) :
    (D.aConst y:F)=D.quotientPair D.markSum y := by
  simp only [aConst,markSum,Nat.cast_sum,ZMod.natCast_zmod_val,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl; intro i mi
  have sel:i∈selected C:=marked_group D hr ▸ mi
  exact D.phase_frequency i (Finset.mem_filter.mp sel).2 y

theorem good_sum_line (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5 ∨ D.nConst=9) (G:GoodPoint D) :
    D.markSum=0 ∨ D.markSum=G.z := by
  let b:=D.quotientPair G.z; let l:=D.quotientPair D.markSum
  have vanish (y:Word 6) (perp:b y=0) : l y=0 := by
    have h:=D.heights_plane hk ev ub y
    have d (u:Word 2) : D.ht y u%2=D.ht y 0%2:=by
      have p:=G.f_constant ev y perp u
      change ((D.ht y u:ℤ):F)=((D.ht y 0:ℤ):F) at p
      exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mp p
    rw [sum_four] at h
    have x:=d r01; have t:=d r10; have w:=d r11
    change D.quotientPair D.markSum y=0
    rw [←D.eval_parity hr,ZMod.natCast_eq_zero_iff]
    rcases m with sz|sz <;> omega
  by_cases z:D.markSum=0
  · exact Or.inl z
  · have nl:l≠0:=by intro e; apply z; apply D.quotientPair_inj hr; simpa only [map_zero] using e
    obtain ⟨a,la⟩ : ∃ x,l x≠0:=by by_contra! no; apply nl; apply LinearMap.ext; exact no
    have l1: l a=1:=(Binary60.Low.bitCases _).resolve_left la
    have b1: b a=1:=(Binary60.Low.bitCases _).resolve_left (fun h=>la (vanish a h))
    apply Or.inr; apply D.quotientPair_inj hr; apply LinearMap.ext; intro x
    change l x=b x
    rcases Binary60.Low.bitCases (b x) with h|h
    · rw [h]; exact vanish x h
    · have v:b (x+a)=0:=by rw [map_add,h,b1]; decide
      have t:=vanish (x+a) v; rw [map_add,l1] at t
      rw [h]; exact (by decide : ∀ a:F,a+1=0 → a=1) _ t

theorem two_force_even (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (top:∀ x:C,wt x.val≤44) (ub:delta C≠128)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5 ∨ D.nConst=9) (many:2≤(nonsing C).card) :
    D.markSum=0 ∧ ∀ y,2∣D.aConst y := by
  have zero:D.markSum=0:=by
    by_contra nz
    have cap:(nonsing C).card≤1:=by
      apply Finset.card_le_one.mpr; intro i mi j mj
      obtain ⟨G,gi⟩:=D.goodPoint_at hk hd ev hf hi top ub i mi
      obtain ⟨H,hj⟩:=D.goodPoint_at hk hd ev hf hi top ub j mj
      have freq (T:GoodPoint D) (mt:T.p∈nonsing C) : D.frequency T.p=D.markSum :=
        (D.frequency_good hr T (Finset.mem_filter.mp (Finset.mem_filter.mp mt).1).2).trans ((D.good_sum_line hk ev ub hr m T).resolve_left nz).symm
      apply D.frequency_inj hi i j (Finset.mem_filter.mp (Finset.mem_filter.mp mi).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp mj).1).2
      rw [←gi,←hj,freq G (gi ▸ mi),freq H (hj ▸ mj)]
    omega
  refine ⟨zero,fun y=> (ZMod.natCast_eq_zero_iff _ 2).mp ?_⟩
  rw [D.eval_parity hr,zero,map_zero,LinearMap.zero_apply]
end Binary57.Chart
