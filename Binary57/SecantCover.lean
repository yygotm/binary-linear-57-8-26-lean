import Binary57.SecantTransfer
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem elliptic_twelve (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (ell:delta C=112) (z:Word 6) (q:D.qBase z=1) : (D.outside z).card=12 := by
  have h:=D.outside_fourier hk ev hr (Or.inr ell) z 0
  have ne:z≠0:=by intro e; rw [e] at q; simp [qBase,halfBit] at q
  have q0:D.qBase 0=0:=by simp [qBase,halfBit]
  simp [pk,pq,ell,q0,q,ne,sign] at h; omega

theorem nonempty_secant (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=2) (ell:delta C=112) (empty:nonsing C=∅)
    (z:Word 6) (q:D.qBase z=1) (many:7≤D.aConst z) :
    ∃ i j:Fin 57,marked C i ∧ marked C j ∧ D.qBase (D.frequency i)=0 ∧ D.qBase (D.frequency j)=0 ∧
    D.quotientPair (D.frequency i) (D.frequency j)=1 ∧ D.frequency i+D.frequency j=z := by
  let J:=(D.group 0).filter (fun i=>D.phase i z=1)
  let P:=J.image D.frequency
  have mk {i} (m:i∈J) : marked C i := by
    have a: i∈selected C := marked_group D hr ▸ (Finset.mem_filter.mp m).1
    exact (Finset.mem_filter.mp a).2
  have qf {i} (m:i∈J) : D.qBase (D.frequency i)=0 := by
    let v:=D.coords.symm (rep C i)
    have eq:D.word v.1 v.2=rep C i:=D.coords.apply_symm_apply _
    have h:=D.q_descends hk ev (by omega) v.1 v.2; rw [eq] at h
    apply (Binary60.Low.bitCases _).resolve_right; intro nq
    have hit:i∈nonsing C:=Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,mk m⟩,h.trans nq⟩
    rw [empty] at hit; exact Finset.notMem_empty _ hit
  have pair {i} (m:i∈J) : D.quotientPair z (D.frequency i)=1 := by
    rw [show D.quotientPair z (D.frequency i)=D.quotientPair (D.frequency i) z from dot_comm _ _,←D.phase_frequency i (mk m)]
    exact (Finset.mem_filter.mp m).2
  have sub:P⊆D.outside z:=by
    intro x hx; obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,qf mi,pair mi⟩
  have size:P.card=D.aConst z:=by
    rw [show P.card=J.card from Finset.card_image_of_injOn (fun i mi j mj=>D.frequency_inj hi i j (mk mi) (mk mj))]
    simp only [J,aConst,Finset.card_filter]; apply Finset.sum_congr rfl; intro i _
    exact (by decide : ∀ b:F,(if b=1 then 1 else 0)=b.val) _
  let g:=Equiv.addRight z
  let Q:=P.map g.toEmbedding
  have sub':Q⊆D.outside z:=by
    intro y my; obtain ⟨x,mx,rfl⟩:=Finset.mem_map.mp my
    obtain ⟨sx,bx⟩:D.qBase x=0 ∧ D.quotientPair z x=1:=(Finset.mem_filter.mp (sub mx)).2
    change x+z∈D.outside z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [D.base_add ev,sx,q,bx]; decide,by rw [map_add,bx,show D.quotientPair z z=0 from Symplectic.alternating ev _]; decide⟩
  have overlap:(P∩Q).Nonempty := by
    by_contra no; have zero:=Finset.not_nonempty_iff_eq_empty.mp no
    have card:=Finset.card_union_add_card_inter P Q
    have le:=Finset.card_le_card (Finset.union_subset sub sub')
    have qsize:Q.card=P.card:=Finset.card_map _
    rw [D.elliptic_twelve hk ev hr ell z q] at le
    rw [zero,Finset.card_empty,qsize,size] at card; omega
  obtain ⟨w,mem⟩:=overlap; obtain ⟨p1,p2⟩:=Finset.mem_inter.mp mem
  obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp p1
  obtain ⟨v,mv,eq⟩:=Finset.mem_map.mp p2
  obtain ⟨j,mj,rfl⟩:=Finset.mem_image.mp mv
  change D.frequency j+z=D.frequency i at eq
  refine ⟨i,j,mk mi,mk mj,qf mi,qf mj,?_,?_⟩
  · rw [←eq,map_add,LinearMap.add_apply,show D.quotientPair (D.frequency j) (D.frequency j)=0 from Symplectic.alternating ev _,pair mj,zero_add]
  · rw [←eq,add_comm (D.frequency j) z,add_assoc,show D.frequency j+D.frequency j=0 from funext (fun t=>CharTwo.add_self_eq_zero ((D.frequency j) t)),add_zero]

theorem high_nonsingular_zero (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2) (ell:delta C=112)
    (empty:nonsing C=∅) (z:Word 6) (q:D.qBase z=1) (many:7≤D.aConst z) : ∃ u,D.ht z u=0 := by
  obtain ⟨i,j,mi,mj,qi,qj,ad,eq⟩:=D.nonempty_secant hk ev hi hr ell empty z q many
  exact eq ▸ D.secant_zero hk hd ev hr ell i j mi mj qi qj ad
end Binary57.Chart
