import Binary57.NineOneProjection
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem phase_filter_size (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2):
    M.outsideMarks.card=D.aConst M.G.z := by
  rw [outsideMarks,aConst,Finset.card_filter]
  exact Finset.sum_congr rfl (fun i _=>(by decide : ∀ c:F,(if c=1 then 1 else 0)=c.val) _)

theorem origin_plane_val (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=9)
    (p:Word 2) (y:Word 4):
    D.layerMass (M.e (p,y))=(D.aConst (M.e (p,y)):ℤ)-4+2*((anis p+hyp4 y).val:ℤ) := by
  have h:=D.heights_plane hk ev (by omega) (M.e (p,y))
  change 2*D.layerMass (M.e (p,y))=_ at h
  rw [m,M.form] at h
  omega

theorem origin_plane_even (p:Word 2) (y:Word 4) (h:p=0 ∨ p=xy):
    2∣D.layerMass (M.e (p,y)) := by
  have e:((D.layerMass (M.e (p,y)):ℤ):F)=0:=by
    change ((∑ r:Word 2,D.ht (M.e (p,y)) r:ℤ):F)=0
    rw [Int.cast_sum]
    have a (r:Word 2):((D.ht (M.e (p,y)) r:ℤ):F)=spike4 y:=M.parity p y h r
    simp only [a]
    exact (by decide : ∀ c:F,(∑ r:Word 2,c)=0) _
  have t:=ZMod.val_intCast (n:=2) (D.layerMass (M.e (p,y)))
  rw [e,ZMod.val_zero,Nat.cast_zero] at t
  omega

theorem eight_mark_impossible (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (eight:D.aConst M.G.z=8) : False := by
  let S:=M.outsideMarks
  let g:=M.G.p
  let n:=M.bucket
  have num:S.card=8:=(M.phase_filter_size ev hr).trans eight
  have gm:g∈D.group 0:=by
    rw [←marked_group D hr]; exact (Finset.mem_filter.mp (show g∈nonsing C from by rw [M.only]; simp [g])).1
  have fm:D.frequency g=M.G.z:=D.frequency_good hr M.G
    ((Finset.mem_filter.mp (show g∈selected C from (marked_group D hr).symm ▸ gm)).2)
  have pg:M.P g=(xy,0):=M.e.injective ((M.e.apply_symm_apply _).trans (fm.trans M.image.symm))
  have ng:g∉S:=by
    intro r
    have a:=M.bill g gm hr ev (xy,0)
    rw [M.image,pg] at a
    have b: D.phase g M.G.z=0:=a.trans (by decide)
    exact zero_ne_one (b.symm.trans (Finset.mem_filter.mp r).2)
  have decomp:Insert.insert g S=D.group 0:=by
    apply Finset.eq_of_subset_of_card_le
    · intro i mi
      rcases Finset.mem_insert.mp mi with rfl|p
      · exact gm
      · exact (Finset.mem_filter.mp p).1
    · rw [Finset.card_insert_of_notMem ng,num]
      exact le_of_eq m
  have eval (p:Word 2) (w:Word 4) (r:p=0 ∨ p=xy):
      (D.aConst (M.e (p,w)):ℤ)=∑ i∈S,((qPair (M.P i).1 p+wPair (M.P i).2 w).val:ℤ) := by
    unfold aConst
    rw [Nat.cast_sum,←decomp,Finset.sum_insert ng,M.bill g gm hr ev,pg]
    have h:qPair xy p+wPair 0 w=0:=by
      rcases r with rfl|rfl
      · exact (by decide : ∀ w:Word 4,qPair xy 0+wPair 0 w=0) w
      · exact (by decide : ∀ w:Word 4,qPair xy xy+wPair 0 w=0) w
    rw [h,ZMod.val_zero,Nat.cast_zero,zero_add]
    exact Finset.sum_congr rfl (fun i mi=>congrArg (fun t:F=>(t.val:ℤ)) (M.bill i (Finset.mem_filter.mp mi).1 hr ev (p,w)))
  have atz (i:Fin 57) (mi:i∈S):qPair (M.P i).1 xy=1:=by
    obtain ⟨a,b⟩:=Finset.mem_filter.mp mi
    have e:=M.bill i a hr ev (xy,0)
    rw [M.image,b,show wPair (M.P i).2 0=0 from (by decide : ∀ w:Word 4,wPair w 0=0) _,add_zero] at e
    exact e.symm
  have same (y:Word 4):
      (D.aConst (M.e (0,y)):ℤ)+(D.aConst (M.e (xy,y)):ℤ)=8 := by
    rw [eval _ _ (Or.inl rfl),eval _ _ (Or.inr rfl),←Finset.sum_add_distrib]
    have rule (i:Fin 57) (mi:i∈S):
        ((qPair (M.P i).1 0+wPair (M.P i).2 y).val:ℤ)+
        ((qPair (M.P i).1 xy+wPair (M.P i).2 y).val:ℤ)=1:=by
      rw [show qPair (M.P i).1 0=0 from (by decide : ∀ p:Word 2,qPair p 0=0) _,atz i mi,zero_add]
      exact (by decide : ∀ b:F,(b.val:ℤ)+(1+b).val=1) _
    rw [Finset.sum_congr rfl rule,Finset.sum_const,nsmul_eq_mul,num]; decide
  have massSum (y:Word 4):D.layerMass (M.e (0,y))+D.layerMass (M.e (xy,y))=2:=by
    rw [M.origin_plane_val hk ev br m,M.origin_plane_val hk ev br m]
    have h:=same y
    have t:(↑(ZMod.val (anis 0+hyp4 y)):ℤ)+↑(ZMod.val (anis xy+hyp4 y))=1:=
      (by decide : ∀ e:F,(↑(ZMod.val (anis 0+e)):ℤ)+↑(ZMod.val (anis xy+e))=1) _
    omega
  have diff (y:Word 4):D.layerMass (M.e (0,y))-D.layerMass (M.e (xy,y))=
      -(transform4 (fun w=>(n w:ℤ)) y+2*sign (hyp4 y)):=by
    rw [M.origin_plane_val hk ev br m,M.origin_plane_val hk ev br m,eval _ _ (Or.inl rfl),
      eval _ _ (Or.inr rfl),M.bin_char]
    have h (i:Fin 57) (mi:i∈S):
        ((qPair (M.P i).1 0+wPair (M.P i).2 y).val:ℤ)-
        ((qPair (M.P i).1 xy+wPair (M.P i).2 y).val:ℤ)= -sign (wPair (M.P i).2 y):=by
      rw [show qPair (M.P i).1 0=0 from (by decide : ∀ p:Word 2,qPair p 0=0) _,atz i mi,zero_add]
      exact (by decide : ∀ b:F,(b.val:ℤ)-(1+b).val= -sign b) _
    have eq:=Finset.sum_congr (s₁:=S) rfl h
    rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib] at eq
    change _= -(∑ i∈M.outsideMarks,sign (wPair (M.P i).2 y)) at eq
    have q:2*((anis 0+hyp4 y).val:ℤ)-2*((anis xy+hyp4 y).val:ℤ)= -2*sign (hyp4 y):=
      (by decide : ∀ b:F,2*((anis 0+b).val:ℤ)-2*((anis xy+b).val:ℤ)= -2*sign b) _
    omega
  have sq (y:Word 4) (ny:y≠0):(transform4 (fun w=>(n w:ℤ)) y+2*sign (hyp4 y))^2=4:=by
    let L:=D.layerMass (M.e (0,y))
    let R:=D.layerMass (M.e (xy,y))
    have non (p:Word 2):0≤D.layerMass (M.e (p,y)):=Finset.sum_nonneg
      (fun r _=>height_nonneg_word hd ev _ (fun h=>ny (congrArg Prod.snd
        (M.e.map_eq_zero_iff.mp (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h))))))
    have G (p:Word 2) (e:p=0 ∨ p=xy):2∣D.layerMass (M.e (p,y)):=M.origin_plane_even p y e
    have l:=G 0 (Or.inl rfl); have r:=G xy (Or.inr rfl)
    have a:=non 0; have b:=non xy
    have s:=massSum y
    have t:=diff y
    have opts:(transform4 (fun w=>(n w:ℤ)) y+2*sign (hyp4 y))=2 ∨
        (transform4 (fun w=>(n w:ℤ)) y+2*sign (hyp4 y))= -2:=by omega
    rcases opts with z|z <;> rw [z] <;> decide
  have org:transform4 (fun w=>(n w:ℤ)) 0+2*sign (hyp4 0)=10:=by
    rw [M.bin_char]
    simp only [(by decide : ∀ x:Word 4,wPair x 0=0),show sign (0:F)=1 by decide,
      show hyp4 0=0 by decide,Finset.sum_const,nsmul_eq_mul,num,mul_one]
    change (S.card:ℤ)+2=10
    rw [num]; decide
  have total:(∑ y:Word 4,(transform4 (fun w=>(n w:ℤ)) y+2*sign (hyp4 y))^2)=160:=by
    have split:=Finset.sum_erase_add (s:=Finset.univ)
      (fun y=>(transform4 (fun w=>(n w:ℤ)) y+2*sign (hyp4 y))^2) (Finset.mem_univ 0)
    rw [org,Finset.sum_congr rfl (fun y my=>sq y (Finset.mem_erase.mp my).1)] at split
    rw [Finset.sum_const,nsmul_eq_mul,show (Finset.univ.erase (0:Word 4)).card=15 by decide] at split
    omega
  have s2:=gaussian_shift4 (fun w=>(n w:ℤ))
  rw [total,M.bin_sign hk ev br hr,num] at s2
  have cap:=M.bin_at_most_two ev hf hi hr
  obtain ⟨s,q⟩:=count_bins4 n cap
  rw [M.bin_total,num] at s
  let singles:Finset (Word 4):=Finset.univ.filter (fun w=>n w=1)
  have sc:singles.card=2:=by change (Finset.univ.filter (fun w=>n w=1)).card=2; omega
  obtain ⟨a,b,ne,ab⟩:=Finset.card_eq_two.mp sc
  have sep : ∀ a b:Word 4,a≠b→(Finset.univ.filter (fun y=>wPair a y≠wPair b y):Finset (Word 4)).Nonempty:=by decide +kernel
  obtain ⟨y,hy⟩:=sep a b ne
  have yy: wPair a y≠wPair b y:=(Finset.mem_filter.mp hy).2
  have pm:M.e (0,y)≠0 ∨ y=0:=by
    by_cases h:y=0
    · exact Or.inr h
    · exact Or.inl (fun e=>h (congrArg Prod.snd (M.e.map_eq_zero_iff.mp e)))
  have cut:(∑ i∈S,((wPair (M.P i).2 y).val:ℤ))%2=0:=by
    have e:=M.origin_plane_even 0 y (Or.inl rfl)
    rw [M.origin_plane_val hk ev br m,eval _ _ (Or.inl rfl)] at e
    simp only [(by decide : ∀ p:Word 2,qPair p 0=0),zero_add] at e
    omega
  have fibre:(∑ w:Word 4,(n w:ℤ)*((wPair w y).val:ℤ))=
      ∑ i∈S,((wPair (M.P i).2 y).val:ℤ):=by
    simp only [n,bucket,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Finset.sum_mul,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>by simp [Finset.sum_ite_eq',Finset.mem_univ])
  have e (x:Word 4):(n x:ℤ)= (if x∈singles then 1 else 0)+2*(if n x=2 then 1 else 0):=by
    have l:n x≤2:=cap x
    simp only [singles,Finset.mem_filter,Finset.mem_univ,true_and]
    interval_cases h:n x <;> decide
  rw [←fibre,Finset.sum_congr rfl (fun x _=>congrArg (fun z:ℤ=>z*(wPair x y).val) (e x))] at cut
  simp only [add_mul,mul_assoc,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at cut
  rw [ab,Finset.sum_pair ne] at cut
  have contradiction : (((wPair a y).val:ℤ)+(wPair b y).val)%2=1:=
    (by decide : ∀ a b:F,a≠b→((a.val:ℤ)+b.val)%2=1) _ _ yy
  omega
end Binary57.Chart.OneProjection
