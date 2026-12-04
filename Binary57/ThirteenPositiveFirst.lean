import Binary57.ThirteenPositiveWeight
import Binary57.BinaryScalarIndex
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart LocalPrices PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def freeTriangle (m:Fin 5):Finset (Word 6):=
  if m=0 then triangle (pt 1) (pt 2) else triangle (pt 12) (pt 20)

def otherPair (m:Fin 5):Finset (Word 6) :=
  if m=0 then {pt 24,pt 32} else {pt 2,pt 32}

def pairTriangle (m:Fin 5):Finset (Word 6) :=
  if m=0 then triangle (pt 24) (pt 32) else triangle (pt 2) (pt 32)

def fixedPositive01 (m:Fin 5):Finset (Word 6):=freeTriangle m∪pairTriangle m

theorem free_is_only {m:Fin 5} (choice:m=0 ∨ m=1) (a b:Word 6)
    (size:(triangle a b).card=3) (inside:triangle a b⊆pairRows m) :
    triangle a b=freeTriangle m := by
  have e:a∈pairRows m:=inside (by simp [triangle])
  have f:b∈pairRows m:=inside (by simp [triangle])
  have s:a+b∈pairRows m:=inside (by simp [triangle])
  obtain rfl|rfl:=choice
  · exact (by decide +kernel : ∀ a∈pairRows 0,∀ b∈pairRows 0,a+b∈pairRows 0→
      (triangle a b).card=3→triangle a b=freeTriangle 0) a e b f s size
  · exact (by decide +kernel : ∀ a∈pairRows 1,∀ b∈pairRows 1,a+b∈pairRows 1→
      (triangle a b).card=3→triangle a b=freeTriangle 1) a e b f s size

theorem two_of_triangle {a b:Word 6} (size:(triangle a b).card=3)
    (x y:Word 6) (nx:x∈triangle a b) (ny:y∈triangle a b) (neq:x≠y):
    triangle a b=triangle x y := by
  have twice (u:Word 6):u+u=0:=funext (fun j=>CharTwo.add_self_eq_zero (u j))
  have cancel (u v:Word 6):u+(u+v)=v:=by rw [←add_assoc,twice,zero_add]
  have sw (u v:Word 6):triangle u v=triangle v u:=by
    ext j
    simp only [triangle,Finset.mem_insert,Finset.mem_singleton,add_comm v u]
    tauto
  have s1:triangle a (a+b)=triangle a b:=by
    ext j
    simp only [triangle,Finset.mem_insert,Finset.mem_singleton,cancel]
    tauto
  have s2:triangle b (a+b)=triangle a b:=by
    have k:b+(a+b)=a:=by rw [add_comm a b,cancel]
    ext j
    simp only [triangle,Finset.mem_insert,Finset.mem_singleton,k]
    tauto
  simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at nx ny
  rcases nx with rfl|rfl|rfl <;> rcases ny with rfl|rfl|rfl
  · exact (neq rfl).elim
  · rfl
  · exact s1.symm
  · exact sw _ _
  · exact (neq rfl).elim
  · exact s2.symm
  · exact s1.symm.trans (sw _ _)
  · exact s2.symm.trans (sw _ _)
  · exact (neq rfl).elim

theorem positive01 (m:Fin 5) (choice:m=0 ∨ m=1) (O:Finset (Word 6))
    (low:pairRows m⊆O) (tri:∃ a b c d:Word 6,Disjoint (triangle a b) (triangle c d) ∧
      (triangle a b).card=3 ∧ (triangle c d).card=3 ∧ O=triangle a b∪triangle c d):
    O=fixedPositive01 m := by
  obtain ⟨a,b,c,d,sep,mA,mB,eq⟩:=tri
  let A:=triangle a b
  let B:=triangle c d
  let P:=pairRows m
  have len:O.card=6:=by rw [eq,Finset.card_union_of_disjoint sep,mA,mB]
  have size:P.card=5:=(pairRows_card m).trans (if_pos choice)
  have one:(O \ P).card=1:=by rw [Finset.card_sdiff_of_subset low,len,size]
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp one
  have zo:z∈O := (Finset.mem_sdiff.mp (show z∈O \ P by rw [hz]; exact Finset.mem_singleton_self z)).1
  have zin:z∈A ∨ z∈B:=Finset.mem_union.mp (eq ▸ zo)
  have outside (x:Word 6) (xo:x∈O) (xz:x≠z): x∈P := by
    by_contra n
    have h: x∈O \ P:=Finset.mem_sdiff.mpr ⟨xo,n⟩
    rw [hz,Finset.mem_singleton] at h
    exact xz h
  have step (U V:Finset (Word 6)) (uv:Disjoint U V) (uV:z∈V) (de:O=U∪V) :
      U⊆P := fun x nx=>outside x (de.symm ▸ Finset.mem_union_left _ nx)
         (fun h=>Finset.disjoint_left.mp uv (h ▸ nx) uV)
  have cover : P=freeTriangle m∪otherPair m:=by
    rcases choice with rfl|rfl <;> decide +kernel
  have point : ∃ x y:Word 6,x≠y ∧
      otherPair m={x,y} ∧ Disjoint (freeTriangle m) (otherPair m) ∧ pairTriangle m=triangle x y := by
    rcases choice with rfl|rfl
    · exact ⟨pt 24,pt 32,by decide,rfl,by decide,rfl⟩
    · exact ⟨pt 2,pt 32,by decide,rfl,by decide,rfl⟩
  obtain ⟨x,y,xy,pa,psep,pq⟩:=point
  have rest (U V:Finset (Word 6)) (eq:O=U∪V) (sep:Disjoint U V) (u:U=freeTriangle m) :
      x∈V ∧ y∈V := by
    have pair (x:Word 6) (xe:x∈otherPair m):x∈V:=by
      have xp:x∈P:=by rw [cover]; exact Finset.mem_union_right _ xe
      have op:x∈O:=low xp
      have nU:x∉U:=fun xu=>Finset.disjoint_left.mp psep (u ▸ xu) xe
      exact (Finset.mem_union.mp (eq ▸ op)).resolve_left nU
    exact ⟨pair x (pa.symm ▸ Finset.mem_insert_self _ _),pair y (pa.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  rcases zin with za|zb
  · have e':O=B∪A:=eq.trans (Finset.union_comm _ _)
    have bF:=free_is_only choice c d mB (step B A sep.symm za e')
    obtain ⟨xv,yv⟩:=rest B A e' sep.symm bF
    have aP:=two_of_triangle mA x y xv yv xy
    change B=freeTriangle m at bF
    change A=triangle x y at aP
    rw [e',bF,aP,←pq]
    all_goals rfl
  · have aF:=free_is_only choice a b mA (step A B sep zb eq)
    obtain ⟨xv,yv⟩:=rest A B eq sep aF
    have bP:=two_of_triangle mB x y xv yv xy
    change A=freeTriangle m at aF
    change B=triangle x y at bP
    change O=A∪B at eq
    rw [eq,aF,bP,←pq]
    all_goals rfl

end Binary57.EightOdd
