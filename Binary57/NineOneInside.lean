import Binary57.NineOneEight
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)
def bits2 (b p:F):Word 2:=![b,p]
def insideBit (x y:Word 4) (p:F):F:=wPair x y+p*hyp4 x
noncomputable def insideMarks := (D.group 0).filter (fun i=>D.phase i M.G.z=0)

theorem projection_g (hr:Module.finrank F (radical C)=2) : M.P M.G.p=(xy,0) := by
  have n:M.G.p∈nonsing C:=by rw [M.only]; simp
  have m:marked C M.G.p:=(Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2
  exact M.e.injective ((M.e.apply_symm_apply _).trans ((D.frequency_good hr M.G m).trans M.image.symm))

theorem inside_complement :
    M.insideMarks=D.group 0 \ M.outsideMarks := by
  ext i
  simp only [insideMarks,outsideMarks,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨hi,eq⟩
    exact ⟨hi,fun he=>zero_ne_one (eq.symm.trans he.2)⟩
  · rintro ⟨hi,hn⟩
    exact ⟨hi,(Binary60.Low.bitCases _).resolve_right (fun eq=>hn ⟨hi,eq⟩)⟩

theorem inner_marks (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=9) (six:D.aConst M.G.z=6) :
    ∃ i j:Fin 57,
    let w1:=(M.P i).2
    let w2:=(M.P j).2
    M.insideMarks={M.G.p,i,j} ∧ M.G.p≠i ∧ M.G.p≠j ∧ i≠j ∧
      (M.P i).1=bits2 (hyp4 w1) 0 ∧ (M.P j).1=bits2 (hyp4 w2) 0 ∧
      w1≠0 ∧ w2≠0 ∧ w1≠w2 := by
  have n:M.outsideMarks.card=6:=(M.phase_filter_size ev hr).trans six
  have c:M.insideMarks.card=3:=by
    rw [M.inside_complement,Finset.card_sdiff_of_subset (show M.outsideMarks⊆D.group 0 from Finset.filter_subset _ _),n]
    change D.nConst-6=3
    rw [m]
  have markg:M.G.p∈selected C:=(Finset.mem_filter.mp (show M.G.p∈nonsing C by rw [M.only]; simp)).1
  have gm:M.G.p∈M.insideMarks:=by
    have t:=M.bill M.G.p ((marked_group D hr) ▸ markg) hr ev (xy,0)
    rw [M.image,M.projection_g hr] at t
    exact Finset.mem_filter.mpr ⟨(marked_group D hr) ▸ markg,t.trans (by decide)⟩
  obtain ⟨i,j,d,eq⟩:=Finset.card_eq_two.mp
    (show (M.insideMarks.erase M.G.p).card=2 by rw [Finset.card_erase_of_mem gm,c])
  have im:i∈M.insideMarks.erase M.G.p:=by rw [eq]; simp
  have jm:j∈M.insideMarks.erase M.G.p:=by rw [eq]; simp
  have ei:i≠M.G.p:=(Finset.mem_erase.mp im).1
  have ej:j≠M.G.p:=(Finset.mem_erase.mp jm).1
  have same:M.insideMarks={M.G.p,i,j}:=by
    rw [←eq,Finset.insert_erase gm]
  have point (i:Fin 57) (mem:i∈M.insideMarks) (ne:i≠M.G.p):
      (M.P i).1=bits2 (hyp4 (M.P i).2) 0 ∧ (M.P i).2≠0 := by
    obtain ⟨a,b⟩:=Finset.mem_filter.mp mem
    have mark:marked C i:=(Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ a)).2
    have t:=M.bill i a hr ev (xy,0)
    rw [M.image,b,show wPair (M.P i).2 0=0 from (by decide : ∀ w:Word 4,wPair w 0=0) _,add_zero] at t
    have q:halfBit (rep C i).val=0:=by
      rcases Binary60.Low.bitCases (halfBit (rep C i).val) with q|q
      · exact q
      · have h:i∈nonsing C:=Finset.mem_filter.mpr ⟨(marked_group D hr).symm ▸ a,q⟩
        rw [M.only,Finset.mem_singleton] at h
        exact (ne h).elim
    have e:=D.q_descends hk ev (by omega) (D.coords.symm (rep C i)).1 (D.coords.symm (rep C i)).2
    rw [show D.word (D.coords.symm (rep C i)).1 (D.coords.symm (rep C i)).2=rep C i from D.coords.apply_symm_apply _,q] at e
    have qz:D.qBase (M.e (M.P i))=0:=by rw [P,M.e.apply_symm_apply]; exact e.symm
    change D.qBase (M.e ((M.P i).1,(M.P i).2))=0 at qz
    rw [M.form] at qz
    have p :(M.P i).1=bits2 (hyp4 (M.P i).2) 0:=
      (by decide : ∀ p:Word 2,∀ x:F,0=qPair p xy→anis p+x=0→p=bits2 x 0) _ _ t qz
    refine ⟨p,fun z=>?_⟩
    have e:M.P i=0:=Prod.ext (p.trans (by rw [z]; decide)) z
    apply D.frequency_ne hf i mark
    exact M.e.symm.injective (e.trans (map_zero M.e.symm).symm)
  have ai:= (Finset.mem_erase.mp im).2
  have aj:= (Finset.mem_erase.mp jm).2
  obtain ⟨qi,ni⟩:=point i ai ei
  obtain ⟨qj,nj⟩:=point j aj ej
  have ne: (M.P i).2≠(M.P j).2:=by
    intro r
    apply d
    have t:M.P i=M.P j:=Prod.ext (by rw [qi,qj,r]) r
    have o (i:Fin 57) (k:i∈M.insideMarks):marked C i:=
      (Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ (Finset.mem_filter.mp k).1)).2
    exact D.frequency_inj hi i j (o i ai) (o j aj) (M.e.symm.injective t)
  exact ⟨i,j,same,Ne.symm ei,Ne.symm ej,d,qi,qj,ni,nj,ne⟩

theorem half_block_mass (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (six:D.aConst M.G.z=6)
    (i j:Fin 57) (marks:M.insideMarks={M.G.p,i,j}) (ai:M.G.p≠i) (aj:M.G.p≠j) (ij:i≠j)
    (qi:(M.P i).1=bits2 (hyp4 (M.P i).2) 0) (qj:(M.P j).1=bits2 (hyp4 (M.P j).2) 0)
    (p:F) (y:Word 4) :
    (D.layerMass (M.e (bits2 0 p,y))+D.layerMass (M.e (bits2 1 p,y)))=
      2*(((insideBit (M.P i).2 y p).val:ℤ)+(insideBit (M.P j).2 y p).val)+
      (if p=0 then 0 else 4*((1+hyp4 y).val:ℤ)) := by
  have n:M.outsideMarks.card=6:=(M.phase_filter_size ev hr).trans six
  let a:=M.e (bits2 0 p,y)
  let b:=M.e (bits2 1 p,y)
  have sum:a+M.G.z=b:=by
    rw [←M.image]
    change M.e (bits2 0 p,y)+M.e (xy,0)=M.e (bits2 1 p,y)
    rw [←map_add]
    congr 1
    exact Prod.ext ((by decide : ∀ p:F,bits2 0 p+xy=bits2 1 p) p) (add_zero _)
  have row (x:Fin 57):
      ((D.phase x a).val:ℤ)+((D.phase x b).val:ℤ)=
        if D.phase x M.G.z=1 then 1 else 2*((D.phase x a).val:ℤ):=by
    rw [←sum,map_add]
    exact (by decide : ∀ a b:F,((a.val:ℤ)+(a+b).val)=(if b=1 then 1 else 2*(a.val:ℤ))) _ _
  have eq:((D.aConst a:ℤ)+(D.aConst b:ℤ))=
      (M.outsideMarks.card:ℤ)+2*(∑ i∈M.insideMarks,((D.phase i a).val:ℤ)):=by
    unfold aConst
    simp only [Nat.cast_sum,←Finset.sum_add_distrib,row]
    rw [←Finset.sum_filter_add_sum_filter_not (s:=D.group 0) (p:=fun i=>D.phase i M.G.z=1)]
    have filt : (D.group 0).filter (fun i=>¬D.phase i M.G.z=1)=M.insideMarks := by
      ext i; simp only [insideMarks,Finset.mem_filter]
      constructor
      · rintro ⟨h,q⟩; exact ⟨h,(Binary60.Low.bitCases _).resolve_right q⟩
      · rintro ⟨h,q⟩; exact ⟨h,fun r=>zero_ne_one (q.symm.trans r)⟩
    rw [filt]
    simp only [outsideMarks,Finset.sum_filter]
     
    simp only [←Finset.sum_filter]
    have h1 (i:Fin 57) (m:i∈M.outsideMarks):
        (if (D.phase i) M.G.z=1 then 1 else 2*((D.phase i a).val:ℤ))=1:=if_pos (Finset.mem_filter.mp m).2
    have h0 (i:Fin 57) (m:i∈M.insideMarks):
        (if (D.phase i) M.G.z=1 then 1 else 2*((D.phase i a).val:ℤ))=2*((D.phase i a).val:ℤ):=
      if_neg (fun e=>zero_ne_one ((Finset.mem_filter.mp m).2.symm.trans e))
    change (∑ x∈M.outsideMarks,_) + (∑ x∈M.insideMarks,_)=_
    rw [Finset.sum_congr rfl h1,Finset.sum_congr rfl h0,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.mul_sum]
    rfl
  have into:M.insideMarks⊆D.group 0:=Finset.filter_subset _ _
  have g0:D.phase M.G.p a=p:=by
    have c:=M.bill M.G.p (into (by rw [marks]; simp)) hr ev (bits2 0 p,y)
    rw [M.projection_g hr] at c
    exact c.trans ((by decide : ∀ p:F,∀ w:Word 4,qPair xy (bits2 0 p)+wPair 0 w=p) p y)
  have h (r:Fin 57) (mr:r∈M.insideMarks) (q:(M.P r).1=bits2 (hyp4 (M.P r).2) 0):
      D.phase r a=insideBit (M.P r).2 y p:=by
    have e:=M.bill r (into mr) hr ev (bits2 0 p,y)
    rw [q] at e
    exact e.trans ((by decide +kernel : ∀ w y:Word 4,∀ p:F,
      qPair (bits2 (hyp4 w) 0) (bits2 0 p)+wPair w y=insideBit w y p) _ _ _)
  have E1:=h i (by rw [marks]; simp) qi
  have E2:=h j (by rw [marks]; simp) qj
  rw [n,marks,Finset.sum_insert (by simp [ai,aj]),Finset.sum_pair ij,g0,E1,E2] at eq
  have Q : (((anis (bits2 0 p)+hyp4 y).val:ℤ)+(anis (bits2 1 p)+hyp4 y).val)=
      if p=0 then 1 else 2*((1+hyp4 y).val:ℤ) :=
    (by decide : ∀ p t:F,((anis (bits2 0 p)+t).val:ℤ)+(anis (bits2 1 p)+t).val=
        if p=0 then 1 else 2*((1+t).val:ℤ)) p _
  change (D.layerMass a+D.layerMass b)=_
  have x:=M.origin_plane_val hk ev br m (bits2 0 p) y
  have z:=M.origin_plane_val hk ev br m (bits2 1 p) y
  change D.layerMass a=_ at x; change D.layerMass b=_ at z
  dsimp only [a,b] at eq x z ⊢
  rcases Binary60.Low.bitCases p with h|h <;>
    rw [h] at Q eq x z ⊢ <;>
    simp only [ZMod.val_zero,ZMod.val_one,Nat.cast_zero,Nat.cast_one,ite_true,ite_false,one_ne_zero] at Q eq ⊢ <;> omega
end Binary57.Chart.OneProjection
