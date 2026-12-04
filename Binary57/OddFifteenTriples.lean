import Binary57.OddFifteenCounts
import Binary57.OddElevenFrameModel

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def tripleSet (a b:Word 8):Finset (Word 8):={a,b,a+b}

namespace PositiveFrame

variable {Ω:Finset (Word 8)} (X:PositiveFrame Ω)

theorem image_pair (c:Bool) (i j:Fin 3) (ne:i≠j):
    Finset.univ.image (X.rows c)=tripleSet (X.rows c i) (X.rows c j):=by
  obtain ⟨k,ik,jk,e⟩:=(by decide : ∀ i j:Fin 3,i≠j→∃ k,i≠k∧j≠k∧({i,j,k}:Finset (Fin 3))=Finset.univ) i j ne
  have r:=X.sum c
  conv_lhs at r => rw [←e]
  rw [Finset.sum_insert (by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro ne ik),
      Finset.sum_pair jk] at r
  have z:X.rows c k=X.rows c i+X.rows c j:=(add_eq_zero_iff_eq _ _).mp (by rw [show X.rows c k+(X.rows c i+X.rows c j)=X.rows c i+(X.rows c j+X.rows c k) by abel]; exact r)
  rw [←e,Finset.image_insert,Finset.image_insert,Finset.image_singleton,z,tripleSet]

theorem two_sixes (c:Bool) (count:((Finset.univ:Finset (Fin 3)).filter (fun i=>wt (X.rows c i)=6)).card=2):
    ∃ i j:Fin 3,i≠j∧wt (X.rows c i)=6∧wt (X.rows c j)=6∧
      Finset.univ.image (X.rows c)=tripleSet (X.rows c i) (X.rows c j) ∧
      wt (X.rows c i+X.rows c j)≠6:=by
  let A:Finset (Fin 3):=Finset.univ.filter (fun i=>wt (X.rows c i)=6)
  obtain ⟨i,j,ne,eq⟩:=Finset.card_eq_two.mp count
  change A={i,j} at eq
  have iA:i∈A:=eq.symm ▸ (Finset.mem_insert_self _ _)
  have jA:j∈A:=eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨i,j,ne,(Finset.mem_filter.mp iA).2,(Finset.mem_filter.mp jA).2,X.image_pair c i j ne,?_⟩
  obtain ⟨k,ik,jk,e⟩:=(by decide : ∀ i j:Fin 3,i≠j→∃ k,i≠k∧j≠k∧({i,j,k}:Finset (Fin 3))=Finset.univ) i j ne
  intro z
  have r:=X.sum c
  conv_lhs at r => rw [←e]
  rw [Finset.sum_insert (by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro ne ik),
      Finset.sum_pair jk] at r
  have p:X.rows c k=X.rows c i+X.rows c j:=(add_eq_zero_iff_eq _ _).mp (by rw [show X.rows c k+(X.rows c i+X.rows c j)=X.rows c i+(X.rows c j+X.rows c k) by abel]; exact r)
  have kA:k∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,p ▸ z⟩
  simp only [eq,Finset.mem_insert,Finset.mem_singleton] at kA
  exact kA.elim (fun h=>ik h.symm) (fun h=>jk h.symm)

def permuted (p:Equiv.Perm (Fin 8)):PositiveFrame (Ω.image (Cost.permute p)) where
  rows c i:=Cost.permute p (X.rows c i)
  images:=by
    conv_lhs => rw [X.images]
    rw [Finset.image_union,Finset.image_image,Finset.image_image]
    rfl
  distinct c:=(Cost.permute p).injective.comp (X.distinct c)
  disjoint i j e:=X.disjoint i j ((Cost.permute p).injective e)
  sum c:=by
    change (∑ i,Cost.permute p (X.rows c i))=0
    rw [←map_sum,X.sum,map_zero]

theorem permuted_counts (p:Equiv.Perm (Fin 8)) (c:Bool) (w:ℕ):
    ((Finset.univ:Finset (Fin 3)).filter (fun i=>wt ((X.permuted p).rows c i)=w))=
      Finset.univ.filter (fun i=>wt (X.rows c i)=w):=by
  ext i
  simp only [Finset.mem_filter,permuted,permute_weight]

end PositiveFrame

theorem fixed_sixes_in_positive {Ω:Finset (Word 8)} {a b s:Word 8} (X:PositiveFrame Ω)
    (p:Equiv.Perm (Fin 8)) (r:Word 8)
    (law:∀ x,oddSpace a b x→wt x=6→x≠s→x∈Ω)
    (back:∀ x,oddSpace a b (Cost.permute p x)→ oddSpace a b x)
    (sr:Cost.permute p s=r):
    ∀ x,oddSpace a b x→wt x=6→x≠r→x∈Ω.image (Cost.permute p):=by
  intro x hx wx nx
  obtain ⟨z,rfl⟩:=(Cost.permute p).surjective x
  exact Finset.mem_image.mpr ⟨z,law z (back z hx) ((permute_weight _ _).symm.trans wx)
    (fun e=>nx (e ▸ sr)),rfl⟩

end Binary57.EightOdd
