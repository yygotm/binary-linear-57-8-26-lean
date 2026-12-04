import Binary57.NineOneInside
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

theorem inside_fourier_gap (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (w:Word 4) :
    D.layerMass (M.e (0,w))-D.layerMass (M.e (xy,w))=
      -(transform4 (fun y=>(M.bucket y:ℤ)) w+2*sign (hyp4 w)) := by
  let a:=M.e (0,w)
  let b:=M.e (xy,w)
  have s:a+M.G.z=b:=by rw [←M.image]; change M.e (0,w)+M.e (xy,0)=M.e (xy,w); rw [←map_add]; simp
  have row (i:Fin 57):
      ((D.phase i a).val:ℤ)-((D.phase i b).val:ℤ)=
        if D.phase i M.G.z=1 then -(sign (D.phase i a)) else 0:=by
    rw [←s,map_add]
    exact (by decide : ∀ a b:F,((a.val:ℤ)-(a+b).val)=if b=1 then -sign a else 0) _ _
  have gap:(D.aConst a:ℤ)-(D.aConst b:ℤ)= -transform4 (fun y=>(M.bucket y:ℤ)) w:=by
    unfold aConst
    simp only [Nat.cast_sum,←Finset.sum_sub_distrib,row,←Finset.sum_filter,Finset.sum_neg_distrib,M.bin_char]
    change -(∑ i∈M.outsideMarks,sign (D.phase i a))=_
    congr 1
    apply Finset.sum_congr rfl
    intro i mi
    have h:=M.bill i (Finset.mem_filter.mp mi).1 hr ev (0,w)
    rw [show ∀ p:Word 2,qPair p 0=0 by decide,zero_add] at h
    exact congrArg sign h
  have r:=M.origin_plane_val hk ev br m 0 w
  have t:=M.origin_plane_val hk ev br m xy w
  have form:2*((anis 0+hyp4 w).val:ℤ)-2*((anis xy+hyp4 w).val:ℤ)= -2*sign (hyp4 w):=
    (by decide : ∀ b:F,2*((anis 0+b).val:ℤ)-2*((anis xy+b).val:ℤ)= -2*sign b) _
  change D.layerMass a-D.layerMass b=_
  change D.layerMass a=_ at r
  change D.layerMass b=_ at t
  change _=(D.aConst a:ℤ)-4+2*((anis 0+hyp4 w).val:ℤ) at r
  change _=(D.aConst b:ℤ)-4+2*((anis xy+hyp4 w).val:ℤ) at t
  omega

theorem six_double_count (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (six:D.aConst M.G.z=6) :
    let d:=(Finset.univ.filter (fun y:Word 4=>M.bucket y=2)).card
    d=1 ∨ d=2 := by
  dsimp only
  obtain ⟨i,j,marks,ai,aj,ij,qi,qj,ni,nj,nij⟩:=M.inner_marks hk ev hf hi br hr m six
  let w1:=(M.P i).2
  let w2:=(M.P j).2
  let n:=M.bucket
  let G (y:Word 4):ℤ:=transform4 (fun w=>(n w:ℤ)) y+2*sign (hyp4 y)
  let d:=(Finset.univ.filter (fun y:Word 4=>n y=2)).card
  change d=1 ∨ d=2
  let h (y:Word 4):ℕ:=(wPair w1 y).val+(wPair w2 y).val
  have gap (y:Word 4):D.layerMass (M.e (0,y))-D.layerMass (M.e (xy,y))= -G y :=
    M.inside_fourier_gap hk ev br hr m y
  have linearSum (y:Word 4):D.layerMass (M.e (0,y))+D.layerMass (M.e (xy,y))=2*(h y:ℤ):=by
    have eq:=M.half_block_mass hk ev br hr m six i j marks ai aj ij qi qj 0 y
    simpa only [show bits2 0 0=0 by decide,show bits2 1 0=xy by decide,insideBit,zero_mul,mul_zero,add_zero,ite_true,
      Nat.cast_add,w1,w2,h] using eq
  have v (p:Word 2) (y:Word 4) (ny:y≠0):0≤D.layerMass (M.e (p,y)):=
    Finset.sum_nonneg (fun r _=>height_nonneg_word hd ev _ (fun h=>ny (congrArg Prod.snd
      (M.e.map_eq_zero_iff.mp (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h))))))
  have at1 (y:Word 4) (hy:h y=1):G y^2=4:=by
    have ny:y≠0:=by intro z; rw [z] at hy; simp [h,show ∀ w:Word 4,wPair w 0=0 by decide] at hy
    have a:=v 0 y ny; have b:=v xy y ny
    have c:=M.origin_plane_even 0 y (Or.inl rfl)
    have d:=M.origin_plane_even xy y (Or.inr rfl)
    have e:=linearSum y; rw [hy] at e
    have g:=gap y
    rcases (show G y=2 ∨ G y= -2 by omega) with h|h <;> rw [h] <;> decide
  have org:G 0=8:=by
    unfold G
    rw [M.bin_char]
    have t:=M.phase_filter_size ev hr
    rw [six] at t
    simp only [show ∀ w:Word 4,wPair w 0=0 by decide,show hyp4 0=0 by decide,
      show sign (0:F)=1 by decide,Finset.sum_const,nsmul_eq_mul,mul_one,t]
    decide
  let B:Finset (Word 4):=Finset.univ.filter (fun y=>h y=1)
  have bcard:B.card=8:=
    (by decide +kernel : ∀ a b:Word 4,a≠0→b≠0→a≠b→
      (Finset.univ.filter (fun y:Word 4=>(wPair a y).val+(wPair b y).val=1)).card=8) w1 w2 ni nj nij
  have nb:(0:Word 4)∉B:=by
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,h,
      show ∀ w:Word 4,wPair w 0=0 by decide,ZMod.val_zero]
    decide
  have lower:(96:ℤ)≤∑ y:Word 4,G y^2:=by
    have a:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun y=>G y^2) (Finset.subset_univ (insert 0 B))
      (fun y _ _=>sq_nonneg _)
    rw [Finset.sum_insert nb,org,Finset.sum_congr rfl (fun y hy=>at1 y (Finset.mem_filter.mp hy).2),
      Finset.sum_const,nsmul_eq_mul,bcard] at a
    exact a
  have num:M.outsideMarks.card=6:=(M.phase_filter_size ev hr).trans six
  have sum:=gaussian_shift4 (fun y=>(n y:ℤ))
  rw [M.bin_sign hk ev br hr,num] at sum
  change (∑ y:Word 4,G y^2)=_ at sum
  obtain ⟨B0,B2⟩:=count_bins4 n (M.bin_at_most_two ev hf hi hr)
  rw [M.bin_total,num] at B0
  have dm:d≤3:=by omega
  have no:d≠3:=by
    intro t
    have noOne:(Finset.univ.filter (fun y:Word 4=>n y=1)).card=0:=by omega
    have evenBin (y:Word 4):(n y)%2=0:=by
      have h:M.bucket y≤2:=M.bin_at_most_two ev hf hi hr y
      change n y≤2 at h
      have n1:n y≠1:=fun e=>Finset.notMem_empty y
        ((Finset.card_eq_zero.mp noOne) ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
      omega
    have diff (y:Word 4):2∣transform4 (fun w=>(n w:ℤ)) y:=by
      apply Finset.dvd_sum
      intro z _
      have p:2∣(n z:ℤ):=by have a:=evenBin z; omega
      exact dvd_mul_of_dvd_left p _
    obtain ⟨y,my⟩:=Finset.card_pos.mp (show 0<B.card by omega)
    have h1: h y=1:=(Finset.mem_filter.mp my).2
    have ny:y≠0:=fun e=>nb (e ▸ my)
    have a:=M.origin_plane_even 0 y (Or.inl rfl)
    have b:=M.origin_plane_even xy y (Or.inr rfl)
    have lo:=v 0 y ny; have hi:=v xy y ny
     
    have more (y:Word 4) : (D.aConst (M.e (0,y)) : ℤ)%2=(h y:ℤ)%2:=by
      have add:(M.insideMarks∪M.outsideMarks)=D.group 0:=by
        rw [M.inside_complement]; exact Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
      have dis:Disjoint M.insideMarks M.outsideMarks:=by rw [M.inside_complement]; exact Finset.sdiff_disjoint
      unfold aConst
      rw [Nat.cast_sum,←add,Finset.sum_union dis,marks,Finset.sum_insert (by simp [ai,aj]),Finset.sum_pair ij]
      have p0:=M.bill M.G.p ((Finset.filter_subset _ _) (show M.G.p∈M.insideMarks by rw [marks]; simp)) hr ev (0,y)
      rw [M.projection_g hr] at p0
      simp only [show ∀ a:Word 2,qPair a 0=0 by decide,zero_add,show ∀ a:Word 4,wPair 0 a=0 by decide] at p0
      have i1:=M.bill i ((Finset.filter_subset _ _) (show i∈M.insideMarks by rw [marks]; simp)) hr ev (0,y)
      have j1:=M.bill j ((Finset.filter_subset _ _) (show j∈M.insideMarks by rw [marks]; simp)) hr ev (0,y)
      simp only [show ∀ a:Word 2,qPair a 0=0 by decide,zero_add] at i1 j1
      rw [p0,i1,j1,ZMod.val_zero,Nat.cast_zero,zero_add]
      have count:(∑ i∈M.outsideMarks,((D.phase i (M.e (0,y))).val:ℤ))=
          ∑ w:Word 4,(n w:ℤ)*(wPair w y).val:=by
        have e (i:Fin 57) (mi:i∈M.outsideMarks):D.phase i (M.e (0,y))=wPair (M.P i).2 y:=by
          have s:=M.bill i (Finset.mem_filter.mp mi).1 hr ev (0,y)
          simpa only [show ∀ a:Word 2,qPair a 0=0 by decide,zero_add] using s
        rw [Finset.sum_congr rfl (fun i mi=>congrArg (fun a:F=>(a.val:ℤ)) (e i mi))]
        simp only [n,bucket,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
          Finset.sum_mul,ite_mul,one_mul,zero_mul]
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl (fun i _=>by simp [Finset.sum_ite_eq',Finset.mem_univ])).symm
      rw [count]
      have two:2∣∑ w:Word 4,(n w:ℤ)*(wPair w y).val:=Finset.dvd_sum (fun w _=>by
        have h2:2∣(n w:ℤ):=by have e:=evenBin w; omega
        exact dvd_mul_of_dvd_left h2 _)
      unfold h
      push_cast
      dsimp only [w1,w2]
      omega
    have r:=M.origin_plane_val hk ev br m 0 y
    have mm:=more y; rw [h1] at mm
    omega
  have squares : (∑ y:Word 4,(n y:ℤ)^2)=6+2*(d:ℤ):=by change _=_+4*(d:ℤ) at B2; omega
  rw [squares] at sum
  omega
end Binary57.Chart.OneProjection
