import Binary57.OddElevenFrameModel

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem frame_bit_count {Γ:Finset (Word 8)} (F:ModelInput.FrameProperties Γ) (i:Fin 8):
    (Γ.filter (fun x=>x i=1)).card=2:=by
  have e:=F.incidence i
  have bit (a:CodeArithmetic.F): (a.val:ℤ)=if a=1 then 1 else 0:=
    (by decide : ∀ a:CodeArithmetic.F,(a.val:ℤ)=if a=1 then 1 else 0) a
  simp only [bit,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at e
  omega

def common13Frame (s:Word 8):Finset (Word 8):=
  {shortPair+longPair1+s,longPair2,s+longPair2,bits8 141,bits8 150}

private theorem common_split (x:Word 8) (m:oddSpace commonA commonB x) (w:wt x=2∨wt x=4):
    (x 2=1→wt x=4∧x 5=0) ∧
    (x 2=0→x 5=1→(x=longPair2∨x=shortPair+longPair2∨x=longPair1+longPair2)) :=
  (by decide +kernel : ∀ x:Word 8,oddSpace commonA commonB x→(wt x=2∨wt x=4)→
    (x 2=1→wt x=4∧x 5=0) ∧
    (x 2=0→x 5=1→(x=longPair2∨x=shortPair+longPair2∨x=longPair1+longPair2))) x m w

theorem thirteen_common_frame (Γ:Finset (Word 8)) (G:ModelInput.FrameProperties Γ) (s:Word 8)
    (sp:s∈threePairs) (ss:s∉Γ) (inc:threePairs.erase s⊆Γ)
    (all:∀ x∈Γ,oddSpace commonA commonB x ∧ (wt x=2∨wt x=4)) :
    ∃ p:Equiv.Perm (Fin 8),Binary57.Cost.permute p firstThree=firstThree ∧
      (∀ x,twoChecks commonA commonB x↔twoChecks commonA commonB (Binary57.Cost.permute p x)) ∧
      (s=shortPair∨s=longPair1) ∧ Binary57.Cost.permute p s=s ∧
      Γ.image (Binary57.Cost.permute p)=common13Frame s:=by
  let Y:=Γ.filter (fun x=>x 2=1)
  let Z:=Γ.filter (fun x=>x 5=1)
  have yc:Y.card=2:=frame_bit_count G 2
  have zc:Z.card=2:=frame_bit_count G 5
  have yz:Disjoint Y Z:=Finset.disjoint_left.mpr (fun x a b=>by
    obtain ⟨m,u⟩:=Finset.mem_filter.mp a
    have e: x 5=0:=(common_split x (all x m).1 (all x m).2).1 u |>.2
    exact zero_ne_one (e.symm.trans (Finset.mem_filter.mp b).2))
  have first:s=shortPair∨s=longPair1:=by
    rcases (show s=shortPair∨s=longPair1∨s=longPair2 from by simpa [threePairs] using sp) with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    subst s
    have k1:shortPair∈Γ:=inc (by decide)
    have k2:longPair1∈Γ:=inc (by decide)
    have s1:Disjoint ({shortPair,longPair1}:Finset (Word 8)) (Y∪Z):=by
      rw [Finset.disjoint_left]
      intro x a b
      have r:x=shortPair∨x=longPair1:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using a
      rcases r with rfl|rfl <;> rcases Finset.mem_union.mp b with b|b <;>
        exact (by
          have h:=(Finset.mem_filter.mp b).2
          exact (by decide : _ ≠ (1:CodeArithmetic.F)) h)
    have sub:({shortPair,longPair1}:Finset (Word 8))∪(Y∪Z)⊆Γ:=by
      intro x e
      rcases Finset.mem_union.mp e with k|k
      · have r:x=shortPair∨x=longPair1:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using k
        exact r.elim (· ▸ k1) (· ▸ k2)
      · exact (Finset.mem_union.mp k).elim (fun e=>(Finset.mem_filter.mp e).1) (fun e=>(Finset.mem_filter.mp e).1)
    have u:=Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint s1,Finset.card_union_of_disjoint yz,yc,zc,
      show ({shortPair,longPair1}:Finset (Word 8)).card=2 by decide,G.size] at u
    omega
  have k2:longPair2∈Γ:=inc (Finset.mem_erase.mpr ⟨first.elim (fun a=>a ▸ (by decide)) (fun a=>a ▸ (by decide)),by decide⟩)
  let t:=shortPair+longPair1+s
  have kt:t∈Γ:=by
    rcases first with h|h
    · have e:t=longPair1:=by rw [show t=shortPair+longPair1+s from rfl,h]; decide
      rw [e]; exact inc (Finset.mem_erase.mpr ⟨h.symm ▸ (by decide),by decide⟩)
    · have e:t=shortPair:=by rw [show t=shortPair+longPair1+s from rfl,h]; decide
      rw [e]; exact inc (Finset.mem_erase.mpr ⟨h.symm ▸ (by decide),by decide⟩)
  have z2:longPair2∈Z:=Finset.mem_filter.mpr ⟨k2,by decide⟩
  obtain ⟨z,zZ,zn⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (show ({longPair2}:Finset (Word 8)).card<Z.card by rw [zc,Finset.card_singleton]; decide)
  have ng:z∈Γ:=(Finset.mem_filter.mp zZ).1
  have z0:z 2=0:=by
    rcases Binary60.Low.bitCases (z 2) with e|e
    · exact e
    · exact False.elim (Finset.disjoint_left.mp yz (Finset.mem_filter.mpr ⟨ng,e⟩) zZ)
  have choice: z=shortPair+longPair2∨z=longPair1+longPair2:=by
    have e: z=longPair2∨z=shortPair+longPair2∨z=longPair1+longPair2:=
      (common_split z (all z ng).1 (all z ng).2).2 z0 (Finset.mem_filter.mp zZ).2
    exact e.resolve_left (fun h=>zn (Finset.mem_singleton.mpr h))

  have wz:z=s+longPair2:=by
    rcases first with h|h <;> rcases choice with e|e
    · rw [h]; exact e
    · have k:t=longPair1:=by rw [show t=shortPair+longPair1+s from rfl,h]; decide
      exact False.elim (G.avoids t kt longPair2 k2 (k.symm ▸ (by decide)) (by rw [k,←e]; exact ng))
    · have k:t=shortPair:=by rw [show t=shortPair+longPair1+s from rfl,h]; decide
      exact False.elim (G.avoids t kt longPair2 k2 (k.symm ▸ (by decide)) (by rw [k,←e]; exact ng))
    · rw [h]; exact e
  obtain ⟨x,xY⟩:=Finset.card_pos.mp (show 0<Y.card by omega)
  have xΓ: x∈Γ:=(Finset.mem_filter.mp xY).1
  let P (a b:Bool):Equiv.Perm (Fin 8):=
    (if a then Equiv.swap 0 1 else Equiv.refl _).trans (if b then Equiv.swap 3 4 else Equiv.refl _)
  have normalize:∀ x:Word 8,oddSpace commonA commonB x→(wt x=2∨wt x=4)→x 2=1→
      ∃ a b:Bool,Binary57.Cost.permute (P a b) x=bits8 141:=by decide +kernel
  obtain ⟨a,b,ax⟩:=normalize x (all x xΓ).1 (all x xΓ).2 (Finset.mem_filter.mp xY).2
  let V:=Binary57.Cost.permute (P a b)
  have fix:∀ a b:Bool,
      Binary57.Cost.permute (P a b) firstThree=firstThree ∧
      (∀ x,twoChecks commonA commonB x↔twoChecks commonA commonB (Binary57.Cost.permute (P a b) x)) ∧
      ∀ x∈threePairs,Binary57.Cost.permute (P a b) x=x:=by decide +kernel
  obtain ⟨f1,f2,f3⟩:=fix a b
  have sv:V s=s:=f3 s sp
  have tv:V t=t:=by
    change V (shortPair+longPair1+s)=_
    rw [map_add,map_add,sv,f3 shortPair (by decide),f3 longPair1 (by decide)]
  let U:Finset (Word 8):={t,longPair2,s+longPair2,bits8 141}
  have sub:U⊆Γ.image V:=by
    intro y m
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨t,kt,tv⟩
    · exact Finset.mem_image.mpr ⟨_,k2,f3 longPair2 (by decide)⟩
    · exact Finset.mem_image.mpr ⟨z,ng,by rw [wz,map_add,sv,f3 longPair2 (by decide)]⟩
    · exact Finset.mem_image.mpr ⟨x,xΓ,ax⟩
  have eu:U.card=4∧(∑ x∈U,x)=bits8 150∧insert (bits8 150) U=common13Frame s:=by
    change ({shortPair+longPair1+s,longPair2,s+longPair2,bits8 141}:Finset (Word 8)).card=4∧_
    rcases first with h|h <;> subst s <;> decide
  refine ⟨P a b,f1,f2,first,sv,?_⟩
  rw [complete_frame _ U (G.permute _) sub eu.1,eu.2.1,eu.2.2]

end Binary57.EightOdd
