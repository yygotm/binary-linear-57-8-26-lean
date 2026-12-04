import Binary57.ThirteenFortyData
import Binary57.FortyLocalCost
import Binary57.LargeFrequencies
namespace Binary57.LocalPrices.EvenAux
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {C:BinaryCode 57} {D:Chart C 6 2} (T:Data)

theorem point_idx (u:Fin 63):idxFin (point u)=u.succ:=idxFin_pt u.succ

theorem at_zero : idxFin (0:Word 6)=0:=Fin.ext index0
theorem pt_zero : pt 0=(0:Word 6):=by decide

theorem cast_sum_list (f:Fin 63→ℕ):
    (((List.ofFn f).sum:ℕ):ℤ)=∑ u:Fin 63,(f u:ℤ) := by
  rw [List.sum_ofFn,Nat.cast_sum]

structure Verified (T:Data) : Prop where
  pivots:∀ a∈T.pivots,∀ j∈T.pivots,
    (∑ i,T.red a i*T.rows i j)=(if a=j then 1 else 0)
  free:Finset.univ.image T.free=Finset.univ \ T.pivots
  zeros:∀ i:Fin 17,(T.zeroRow i).val≠0 ∧ T.heights (T.zeroRow i)=0
  eval:∀ x j,T.hitOK x j
  shape:(∀ x:Fin 64,T.heights x≤6 ∧ T.heights x%2=0 ∧ T.quadratic x≤1) ∧
    (∑ i:Fin 63,(T.heights i.succ)^2)=300
  price:∀ a b:Fin 32,PricePair T a b

theorem base_inequality :
    ∀ v j:Fin 7,j.val≤v.val→v.val%2=0→
      ((v.val-1:ℕ):ℤ)*(j.val%2:ℕ)≤(j.val:ℤ)*(v.val-j.val) := by decide +kernel

theorem baseLocal (v:ℕ) (u:ℤ) (cap:v≤6) (even:v%2=0) (nonneg:0≤u) (le:u≤v):
    ((v-1:ℕ):ℤ)*((u:F).val:ℤ)≤u*((v:ℤ)-u) := by
  let w:Fin 7:=⟨v,by omega⟩
  let j:Fin 7:=⟨u.toNat,by omega⟩
  have h:(j.val:ℤ)=u:=Int.toNat_of_nonneg nonneg
  have b:=base_inequality w j (by change u.toNat≤v; omega) even
  have jmod:((j.val%2:ℕ):ℤ)=((u:F).val:ℤ):=by
    rw [Int.natCast_mod,h,ZMod.val_intCast]
  change ((v-1:ℕ):ℤ)*((j.val%2:ℕ):ℤ)≤(j.val:ℤ)*((v:ℤ)-j.val) at b
  rwa [jmod,h] at b

theorem no_model (V:Verified T) (E:Word 6≃ₗ[F] Word 6)
    (law:∀ x:Word 6,x≠0→D.layerMass (E x)=T.height x)
    (quad:∀ x:Word 6,(D.qBase (E x)).val=T.quad x)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (top:∀ x:C,wt x.val≤44) : False := by
  let M:MassModel D T.height:=⟨E,law⟩
  let G (a:Word 2) (x:Word 6):F:=D.halfMass (E x) a
  let n (a:Word 2):ℕ:=(D.group (dotHom a)).card
  let L (a:Word 2) (x:Word 6):ℤ:=D.loss (E x) a
  have square':(∑ x∈Finset.univ.erase 0,(T.height x)^2)=300:=by
    rw [←sum_nonzero]
    simp only [Data.height,point_idx,←Nat.cast_pow,←Nat.cast_sum,V.shape.2,Nat.cast_ofNat]
  have budgets (a:Word 2) (ne:a≠0) (sz:n a=16 ∨ n a=12) :
      (∑ x∈Finset.univ.erase 0,L a x)=if n a=16 then 27 else 36 := by
    have b:=M.loss_total hk ev hi (by omega) a ne
    change 16*(∑ x∈Finset.univ.erase 0,L a x)=
      4*(∑ x∈Finset.univ.erase 0,(T.height x)^2)-64*(n a:ℤ)+(n a:ℤ)^2 at b
    rw [square'] at b
    rcases sz with r|r <;> rw [r] at b ⊢ <;> norm_num at b ⊢ <;> omega
  have origin (a:Word 2) (ne:a≠0) (sz:n a=16 ∨ n a=12) :
      (G a 0).val=if n a=16 then 1 else 0 := by
    have d:D.layerMass 0= -6:=by
      have z:=D.heights_plane hk ev (by omega) 0
      change 2*D.layerMass 0=_ at z
      rw [m,show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst]] at z
      norm_num at z
      omega
    have h:=M.parity_origin hk ev (by omega) a ne
    rw [d] at h
    change 4*D.halfMass (E 0) a=(n a:ℤ)-12 at h
    unfold G
    rcases sz with r|r
    · rw [r] at h ⊢
      rw [show D.halfMass (E 0) a=1 by omega]; decide
    · rw [r] at h ⊢
      rw [show D.halfMass (E 0) a=0 by omega]; decide
  have form (a:Word 2) (ne:a≠0):∃ c:Fin 32,∀ x:Fin 64,(G a (pt x.val)).val=T.bit c x := by
    have d : degreeLE 2 (G a) :=
      degree_precomp (G:=Word 6) (H:=Word 6) 2 E.toLinearMap.toAddMonoidHom
        (fun y:Word 6=>((D.halfMass y a:ℤ):F)) (D.halfMass_degree ev a ne)
    apply span T V.pivots V.free V.zeros V.eval _ d
    intro x nx z
    have l:=D.half_bounds hd ev (E x) (E.map_ne_zero_iff.mpr nx) a
    rw [law x nx,z] at l
    change (D.halfMass (E x) a:F)=0
    rw [le_antisymm l.2 l.1,Int.cast_zero]
  have baseline (a:Word 2) (ne:a≠0) (sz:n a=16 ∨ n a=12) (c:Fin 32) (eq:∀ x:Fin 64,(G a (pt x.val)).val=T.bit c x) :
      (baseCost T c:ℤ)≤(if n a=16 then 27 else 36) := by
    unfold baseCost
    rw [cast_sum_list]
    have h (i:Fin 63):(((T.heights i.succ-1:ℕ)*T.bit c i.succ:ℕ):ℤ)≤ L a (point i) := by
      have b:=D.half_bounds hd ev _ (E.map_ne_zero_iff.mpr (point_ne i)) a
      rw [law (point i) (point_ne i),Data.height,point_idx] at b
      have p:=baseLocal (T.heights i.succ) (D.halfMass (E (point i)) a)
        (V.shape.1 i.succ).1 (V.shape.1 i.succ).2.1 b.1 b.2
      rw [show ((D.halfMass (E (point i)) a:F)).val=T.bit c i.succ from eq i.succ] at p
      unfold L loss
      rw [law (point i) (point_ne i),Data.height,point_idx,Nat.cast_mul]
      exact p
    have h':=budgets a ne sz
    rw [←sum_nonzero] at h'
    exact (Finset.sum_le_sum (fun i _=>h i)).trans_eq h'
  have fs:List.Perm [n r01,n r10,n r11] [16,16,12]:=
    (D.large_frequency hk hd ev hf hi br hr empty (by omega)).2.2.1 m
  have mem (N:ℕ) (mx:N∈[n r01,n r10,n r11]):N=16 ∨ N=12:=by simpa using fs.mem_iff.mp mx
  have ar:=mem (n r01) (by simp); have br':=mem (n r10) (by simp); have cr:=mem (n r11) (by simp)
  have tot:=fs.sum_eq
  change n r01+(n r10+(n r11+0))=16+(16+(12+0)) at tot
  obtain ⟨a,b,c,sa,sb,sc,rot⟩ : ∃ a b c:Word 2,n a=16 ∧ n b=16 ∧ n c=12 ∧
      ((a=r01 ∧ b=r10 ∧ c=r11) ∨ (a=r10 ∧ b=r11 ∧ c=r01) ∨ (a=r11 ∧ b=r01 ∧ c=r10)) := by
    rcases (show (n r01=16 ∧ n r10=16 ∧ n r11=12) ∨ (n r10=16 ∧ n r11=16 ∧ n r01=12) ∨
        (n r11=16 ∧ n r01=16 ∧ n r10=12) by omega) with p|p|p
    · exact ⟨r01,r10,r11,p.1,p.2.1,p.2.2,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨r10,r11,r01,p.1,p.2.1,p.2.2,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    · exact ⟨r11,r01,r10,p.1,p.2.1,p.2.2,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
  have ne:a≠0 ∧ b≠0 ∧ c≠0:=by rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  obtain ⟨A,pA⟩:=form a ne.1
  obtain ⟨B,pB⟩:=form b ne.2.1
  have C0 (x:Fin 64):(G c (pt x.val)).val=T.bit (plus5 A B) x := by
    have H:=three_bits M (pt x.val)
    change G r01 (pt x.val)+G r10 (pt x.val)+G r11 (pt x.val)=0 at H
    have e:G a (pt x.val)+G b (pt x.val)=G c (pt x.val):=by
      rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        first | exact (by decide : ∀ x y z:F,x+y+z=0→x+y=z) _ _ _ H
              | exact (by decide : ∀ x y z:F,x+y+z=0→y+z=x) _ _ _ H
              | exact (by decide : ∀ x y z:F,x+y+z=0→z+x=y) _ _ _ H
    rw [←e,(by decide : ∀ a b:F,(a+b).val=(a.val+b.val)%2),pA,pB,bit_add]
  have condition (a:Word 2) (ne:a≠0) (c:Fin 32) (eq:∀ x:Fin 64,(G a (pt x.val)).val=T.bit c x)
      (s:n a=16 ∨ n a=12) :
      T.bit c 0=(if n a=16 then 1 else 0) ∧ (baseCost T c:ℤ)≤(if n a=16 then 27 else 36) := by
    refine ⟨?_,baseline a ne s c eq⟩
    rw [←eq 0,show (0:Fin 64).val=0 from rfl,pt_zero]
    exact origin a ne s
  have fA:=condition a ne.1 A pA (Or.inl sa)
  have fB:=condition b ne.2.1 B pB (Or.inl sb)
  have fC:=condition c ne.2.2 (plus5 A B) C0 (Or.inr sc)
  rw [sa,if_pos rfl,if_pos rfl] at fA
  rw [sb,if_pos rfl,if_pos rfl] at fB
  rw [sc,if_neg (by decide : (12:ℕ)≠16),if_neg (by decide : (12:ℕ)≠16)] at fC
  have price:90<fixedCost T A B (plus5 A B):=
    V.price A B fA.1 fB.1 fC.1 (by exact_mod_cast fA.2) (by exact_mod_cast fB.2) (by exact_mod_cast fC.2)
  have pointwise (i:Fin 63):
      (evalLow (T.heights i.succ) (T.quadratic i.succ)
        (T.bit A i.succ+T.bit B i.succ+T.bit (plus5 A B) i.succ):ℤ)≤
      L a (point i)+L b (point i)+L c (point i) := by
    have h:=even_local_cost D hk hd ev hf hi br hr empty m top (E (point i))
      (E.map_ne_zero_iff.mpr (point_ne i)) (T.heights i.succ)
      (by rw [law (point i) (point_ne i),Data.height,point_idx])
      (V.shape.1 i.succ).1 (V.shape.1 i.succ).2.1
    dsimp only at h
    rw [quad,Data.quad,point_idx,Fin.sum_univ_three,Fin.sum_univ_three] at h
    change (evalLow (T.heights i.succ) (T.quadratic i.succ)
      ((G r01 (point i)).val+(G r10 (point i)).val+(G r11 (point i)).val):ℤ)≤
      L r01 (point i)+L r10 (point i)+L r11 (point i) at h
    rw [←pA,←pB,←C0,show pt i.succ.val=point i from rfl]
    rcases rot with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simpa only [add_assoc,add_comm,add_left_comm] using h
  have h:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin 63)))=>pointwise i)
  simp only [Finset.sum_add_distrib,sum_nonzero] at h
  rw [budgets a ne.1 (Or.inl sa),budgets b ne.2.1 (Or.inl sb),budgets c ne.2.2 (Or.inr sc),sa,sb,sc] at h
  have pr:(90:ℤ)<(fixedCost T A B (plus5 A B):ℤ):=by exact_mod_cast price
  rw [fixedCost,cast_sum_list] at pr
  dsimp only at pr
  norm_num at h
  exact (not_lt_of_ge h) pr
end Binary57.LocalPrices.EvenAux
