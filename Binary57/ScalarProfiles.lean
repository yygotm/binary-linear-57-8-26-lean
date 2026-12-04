import Binary57.LargeFrequencies
import Binary57.ScalarHighCut
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart Marks JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def rootSwap : Equiv.Perm (Fin 3):=Equiv.swap 0 1

theorem reorder_three_sizes (u v:Fin 3→ℕ) (h:(List.ofFn u).Perm (List.ofFn v)) :
    ∃ e:Equiv.Perm (Fin 3),∀ i,u (e i)=v i := by
  let enc (n:ℕ):Fin 3:=if n=v 0 then 0 else if n=v 1 then 1 else 2
  have dec (i:Fin 3):v (enc (v i))=v i:=by
    fin_cases i <;> unfold enc <;> split_ifs <;> simp_all
  have atU (i:Fin 3):v (enc (u i))=u i:=by
    obtain ⟨j,e⟩:=List.mem_ofFn.mp (h.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))
    rw [←e,dec]
  have p:=h.map enc
  simp only [List.map_ofFn,Function.comp_def] at p
  have cast3 : ∀ r s:Fin 3→Fin 3,(List.ofFn r).Perm (List.ofFn s) →
      ∃ e:Equiv.Perm (Fin 3),∀ i,r (e i)=s i := by decide +kernel
  obtain ⟨e,law⟩:=cast3 _ _ p
  exact ⟨e,fun i=>(atU (e i)).symm.trans ((congrArg v (law i)).trans (dec i))⟩

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem sizes_and_roots (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) :
    ∀ g:Fin 3,((D.group (dotHom (threeDirections g))).card:ℤ)+
      4*D.ht 0 (threeDirections (rootSwap g))=29-(D.nConst:ℤ) := by
  let n (ξ:Word 2):ℕ:=(D.group (dotHom ξ)).card
  have total:=D.two_group_total
  change (∑ ξ,n ξ)=57 at total
  have nz:n 0=D.nConst:=by dsimp [n,nConst]; rw [(dotHom_eq_zero _).mpr rfl]
  rw [sum_four,nz] at total
  have weights (u:Word 2) :
      4*D.ht 0 u=((∑ ξ:Word 2,n ξ*(dot u ξ).val:ℕ):ℤ)-28 := by
    have p:=D.ht_point hk ev (by omega) 0 u
    rw [D.two_root_weight_sum,qBase,map_zero,Submodule.coe_zero,halfBit,hammingNorm_zero] at p
    simpa [n] using p
  have a:=weights r01
  have b:=weights r10
  have c:=weights r11
  rw [sum_four] at a b c
  change 4*D.ht 0 r01 = ((n 0*0+n r01*1+n r10*0+n r11*1:ℕ):ℤ)-28 at a
  change 4*D.ht 0 r10 = ((n 0*0+n r01*0+n r10*1+n r11*1:ℕ):ℤ)-28 at b
  change 4*D.ht 0 r11 = ((n 0*0+n r01*1+n r10*1+n r11*0:ℕ):ℤ)-28 at c
  simp only [mul_zero,mul_one,zero_add,add_zero,Nat.cast_add,nz] at a b c
  intro g
  fin_cases g
  · change (n r01:ℤ)+4*D.ht 0 r10=29-(D.nConst:ℤ)
    omega
  · change (n r10:ℤ)+4*D.ht 0 r01=29-(D.nConst:ℤ)
    omega
  · change (n r11:ℤ)+4*D.ht 0 r11=29-(D.nConst:ℤ)
    omega

theorem actual_roots (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (large:9≤D.nConst) (perm:Equiv.Perm (Fin 3)) (n:Fin 3→ℕ)
    (sizes:∀ g,(D.group (dotHom (threeDirections (perm g)))).card=n g)
    (roots:Fin 3→Fin 3) (known:∀ g,(n g:ℤ)+4*(roots g).val=29-(D.nConst:ℤ)) :
    ∃ rel:Fin 3→Fin 3, (∀ g,(rel g).val=D.ht 0 (threeDirections g)) ∧
      (List.ofFn rel).Perm (List.ofFn roots) := by
  let rel (g:Fin 3):Fin 3:=⟨(D.ht 0 (threeDirections g)).toNat,by
    have h:=D.large_root_cap hk hd ev hf hi br hr empty large (threeDirections g)
      ((by decide : ∀ g:Fin 3,threeDirections g≠0) g)
    omega⟩
  have val (g:Fin 3):((rel g).val:ℤ)=D.ht 0 (threeDirections g):=
    Int.toNat_of_nonneg (D.large_root_cap hk hd ev hf hi br hr empty large (threeDirections g)
      ((by decide : ∀ g:Fin 3,threeDirections g≠0) g)).1
  refine ⟨rel,val,?_⟩
  let E:Equiv.Perm (Fin 3):=perm.trans rootSwap
  have eq:rel ∘ E=roots:=by
    funext g
    apply Fin.ext
    have a:=sizes_and_roots D hk ev br (perm g)
    rw [sizes] at a
    have b:=known g
    have c:=val (E g)
    change ((rel (E g)).val:ℤ)=D.ht 0 (threeDirections (rootSwap (perm g))) at c
    change (rel (E g)).val=(roots g).val
    omega
  have p:=E.ofFn_comp_perm rel
  rw [eq] at p
  exact p.symm

end Binary57.LocalPrices
