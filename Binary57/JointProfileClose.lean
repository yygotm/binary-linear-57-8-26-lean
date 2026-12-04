import Binary57.JointFamilyCheck
import Binary57.ScalarXor
import Mathlib.Data.Fin.Tuple.Sort
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Marks Chart PairNormal JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {r d:ℕ} {A:ScalarFamily r d} {C:BinaryCode 57} {D:Chart C 6 2}

def Eligible (A:ScalarFamily r d) (p:Option Point):Prop :=
  ∀ i:Point,p=some i → (A.bit i.succ)=1 ∧ 5≤A.height i.succ

instance (A:ScalarFamily r d) (p:Option Point):Decidable (Eligible A p) := by unfold Eligible; infer_instance

theorem selected_eligible (M:MassModel D A.mass) (hk:rank C=8)
    (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=2*A.h+1) (big:D.nConst=13 ∨ D.nConst=15)
    (cap:∀ x:C,wt x.val≤42) (q:∀ i:Point,D.qBase (M.coord (point i))=A.bit i.succ) :
    ∃ e:Option Point,Eligible A e ∧
      (∀ i:Point,(∃ x:Word 2,D.ht (M.coord (point i)) x=4)→e.isSome=true) ∧
      ∀ i:Point,e=some i→∃ x:Word 2,D.ht (M.coord (point i)) x=4 := by
  by_cases yes:∃ i:Point,∃ x:Word 2,D.ht (M.coord (point i)) x=4
  · obtain ⟨i,x,hx⟩:=yes
    refine ⟨some i,?_,fun _ _=>rfl,?_⟩
    · intro j e
      have v:j=i:=(Option.some.inj e).symm
      subst j
      let z:=M.coord (point i)
      have nz:z≠0:=M.coord.map_ne_zero_iff.mpr (point_ne i)
      have ht:=D.ht_point hk ev (by omega) z x
      have wt:=cap (D.word z x)
      change D.ht z x=4 at hx
      rw [hx] at ht
      have oneq:D.qBase z=1:=by
        apply (Binary60.Low.bitCases _).resolve_left
        intro zq
        rw [zq,ZMod.val_zero] at ht
        omega
      refine ⟨(q i).symm.trans oneq,?_⟩
      obtain ⟨j,on⟩:=active_bit (show D.word z x≠0 from fun eq=>nz
        (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp eq)))
      have p:=D.total_product_at hk ev hf hi br hr empty z nz x j on
      have nn:=product_nonneg hd ev (D.word z x) j on
      have eq:D.layerMass z=A.height i.succ:= (M.off (point i) (point_ne i)).trans (A.mass_point i)
      rw [hx,oneq,ZMod.val_one,eq] at p
      omega
    · intro j h
      have e:j=i:=(Option.some.inj h).symm
      exact ⟨x,e ▸ hx⟩
  · refine ⟨none,?_,?_,?_⟩
    · intro i h
      cases h
    · intro i h
      exact (yes ⟨i,h⟩).elim
    · intro i h
      cases h

theorem sorted_equal_sizes (n b:Fin 3→ℕ)
    (size:n=(![16,16,12]:Fin 3→ℕ) ∨ n=fun _=>14):
    ∃ σ:Equiv.Perm (Fin 3),(∀ g,n (σ g)=n g) ∧ b (σ 0)≤b (σ 1) ∧
      (n 1=n 2→b (σ 1)≤b (σ 2)) := by
  rcases size with h|h
  · subst n
    by_cases ord:b 0≤b 1
    · exact ⟨Equiv.refl _,fun _=>rfl,ord,fun h=>(by decide : ¬(16:ℕ)=12) h |>.elim⟩
    · refine ⟨Equiv.swap 0 1,(by decide),?_,?_⟩
      · change b 1≤b 0
        omega
      · intro h
        exact ((by decide : ¬(16:ℕ)=12) h).elim
  · subst n
    let g:=Tuple.sort b
    refine ⟨g,fun _=>rfl,Tuple.monotone_sort b (by decide),fun _=>Tuple.monotone_sort b (by decide)⟩

theorem no_fixed_joint_profile (M:MassModel D A.mass) (V:A.Valid) (I:FamilyIndex A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=2*A.h+1) (big:D.nConst=13 ∨ D.nConst=15) (cap:∀ x:C,wt x.val≤42)
    (b11:11≤Binary60.lines C Finset.univ) (q:∀ x:Word 6,D.qBase (M.coord x)=A.form x)
    (perm:Equiv.Perm (Fin 3)) (n:Fin 3→ℕ) (nform:n=(![16,16,12]:Fin 3→ℕ) ∨ n=fun _=>14)
    (sizes:∀ g,(D.group (dotHom (threeDirections (perm g)))).card=n g)
    (lo:∀ g,2*A.h≤n g) (roots:Fin 3→Fin 3)
    (known:∀ g,(n g:ℤ)+4*(roots g).val=29-(D.nConst:ℤ))
    (lower:ℕ→ℕ→ℤ)
    (classification:∀ g b,b∈A.masks→ScalarClaim I (n g) b (lower (n g) b))
    (small:∀ b∈A.masks,b<2^16)
    (table:∀ b:Fin 3→ℕ,(∀ g,b g∈A.masks)→b 2=(b 0)^^^(b 1)→b 0≤b 1→(n 1=n 2→b 1≤b 2)→
      (∀ g,lower (n g) (b g)≤A.budget (n g))→
      (∑ g:Fin 3,lower (n g) (b g))+highTotal I n b roots≤profileBudget A n→
      ∀ e:Option Point,Eligible A e→∃ J:Model,ModelMatches I n b e J ∧ JointOutcome J) : False := by
  have ptq (i:Point):D.qBase (M.coord (point i))=A.bit i.succ:=by
    rw [q,ScalarFamily.form,show (⟨idx (point i),index_lt _⟩:Fin 64)=i.succ from Fin.ext (pointIndex i)]
  obtain ⟨H⟩:=realized_fixed_profile M V I hk hd ev hf hi br hr empty m (by omega) cap ptq
    perm n sizes lo roots known (fun g=>lower (n g)) classification
  obtain ⟨σ,same,a,b⟩:=sorted_equal_sizes n H.b nform
  let p:Equiv.Perm (Fin 3):=σ.trans perm
  let B (g:Fin 3):ℕ:=H.b (σ g)
  let F0 (g:Fin 3):Fit M (A.slice V) A.side (threeDirections (p g)):=H.fit (σ g)
  have eqsize (g:Fin 3):(D.group (dotHom (threeDirections (p g)))).card=n g:=
    (sizes (σ g)).trans (same g)
  have nbits (g:Fin 3) (i:Point):((F0 g).half (point i):F).val=I.parity A (n g) (B g) i.succ:=by
    rw [←same g]
    exact H.bits (σ g) i
  have lowerSum:(∑ g:Fin 3,lower (n g) (B g))=∑ g:Fin 3,lower (n g) (H.b g):=by
    have s:=Equiv.sum_comp σ (fun g=>lower (n g) (H.b g))
    simpa only [same,Function.comp_apply,B] using s
  have paritySum (i:Fin 64):
      (∑ g:Fin 3,I.parity A (n g) (B g) i)=∑ g:Fin 3,I.parity A (n g) (H.b g) i := by
    have s:=Equiv.sum_comp σ (fun g=>I.parity A (n g) (H.b g) i)
    simpa only [same,B,Function.comp_apply] using s
  have hsum:highTotal I n B roots=highTotal I n H.b roots := by
    unfold highTotal
    apply Finset.sum_congr rfl
    intro i _
    unfold highFloor
    rw [paritySum i.succ]
  have total:(∑ g:Fin 3,lower (n g) (B g))+highTotal I n B roots≤profileBudget A n:=by
    rw [lowerSum,hsum]
    exact H.totalBound
  have each (g:Fin 3):lower (n g) (B g)≤A.budget (n g):=by
    rw [←same g]
    exact H.scalarBound (σ g)
  have xor:=fit_xor M V p F0 B (fun g=>small _ (H.mem (σ g))) (fun g=>H.coeff (σ g))
  obtain ⟨e,eligible,selected,hit⟩:=selected_eligible M hk hd ev hf hi br hr empty m big cap ptq
  obtain ⟨J,fit,out⟩:=table B (fun g=>H.mem (σ g)) xor a b each total e eligible
  exact unrealized_joint M V I hk hd ev hf hi br hr empty m big (fun x=>(cap x).trans (by decide))
    b11 q p n B eqsize F0 nbits e selected hit J fit out

end Binary57.LocalPrices
