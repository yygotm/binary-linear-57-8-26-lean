import Binary57.TwoGoodDescent
import Binary57.AnisotropicSplit4
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C:BinaryCode 57} (D:Chart C 6 2)

def qPair (a b:Word 2):F:=anis (a+b)+anis a+anis b
def wPair (a b:Word 4):F:=hyp4 (a+b)+hyp4 a+hyp4 b
def Omega4:Finset (Word 4):=Finset.univ.filter (fun x=>hyp4 x=1)
theorem omega_card:Omega4.card=6:=by decide +kernel
def xy : Word 2:=Isotropic.unit 2 0
def yy : Word 2:=Isotropic.unit 2 1
def both2 : Word 2:=xy+yy

theorem anis_split_pair (ev:∀ x:C,2∣wt x.val) (E:(Word 2×Word 4)≃ₗ[F] Word 6)
    (law:∀ a b,D.qBase (E (a,b))=anis a+hyp4 b)
    (a c:Word 2) (b d:Word 4):
    D.quotientPair (E (a,b)) (E (c,d))=qPair a c+wPair b d:=by
  have x:=law (a+c) (b+d)
  change D.qBase (E ((a,b)+(c,d)))=_ at x
  rw [map_add,D.base_add_symm ev,law,law] at x
  unfold qPair wPair
  have bit (t:F):t+t=0:=CharTwo.add_self_eq_zero _
  linear_combination x - bit (anis a) - bit (anis c) - bit (hyp4 b) - bit (hyp4 d)

private theorem count_row (x:Word 2) (w:Word 4)
    (z:(x,w)≠0) (q:anis x+hyp4 w=0) :
    (∑ y∈Omega4,((qPair x both2+wPair w y).val:ℤ))=(if x=both2 then 2 else 4) :=
  (by decide +kernel : ∀ x:Word 2,∀ w:Word 4,(x,w)≠0→anis x+hyp4 w=0→
    (∑ y∈Omega4,((qPair x both2+wPair w y).val:ℤ))=(if x=both2 then 2 else 4)) x w z q

private theorem axis_row : ∀ x:Word 2,((qPair x xy).val:ℤ)+(qPair x yy).val≤1+(if x=both2 then 1 else 0) := by decide
private theorem axes_omega : ∀ y∈Omega4, (qPair xy both2+wPair 0 y)=1 ∧ (qPair yy both2+wPair 0 y)=1 :=
  by decide

theorem nine_two_zero_cut (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (two:(nonsing C).card=2) :
    ∃ (G H:GoodPoint D) (E:(Word 2×Word 4)≃ₗ[F] Word 6),
      E (xy,0)=G.z ∧ E (yy,0)=H.z ∧
      D.quotientPair G.z H.z=1 ∧ nonsing C={G.p,H.p} ∧
      (∀ p w,D.qBase (E (p,w))=anis p+hyp4 w) ∧
      (∑ w∈Omega4,D.layerMass (E (both2,w)))≤10 ∧
      ∃ w∈Omega4,D.layerMass (E (both2,w))=0 := by
  obtain ⟨i,j,ij,eq⟩:=Finset.card_eq_two.mp two
  have mi:i∈nonsing C:=by rw [eq]; simp
  have mj:j∈nonsing C:=by rw [eq]; simp
  obtain ⟨G,gi⟩:=D.goodPoint_at hk hd ev hf hi top (by omega) i mi
  obtain ⟨H,hj⟩:=D.goodPoint_at hk hd ev hf hi top (by omega) j mj
  have pair:G.p≠H.p:=fun w=>ij (gi.symm.trans (w.trans hj))
  have gh:=G.distinct_pair hk hd ev hi (by omega) (Or.inr m) H pair
  obtain ⟨E,eG,eH,law⟩:=D.anisotropic_split4 hk ev br hr G.z H.z G.one H.one gh
  have ns:nonsing C={G.p,H.p}:=by rw [gi,hj]; exact eq
  change E (xy,0)=G.z at eG
  change E (yy,0)=H.z at eH
  let T:=D.group 0
  let J:=T \ nonsing C
  let x (i:Fin 57):Word 2:=(E.symm (D.frequency i)).1
  let w (i:Fin 57):Word 4:=(E.symm (D.frequency i)).2
  let c:ℤ:=∑ i∈J,if x i=both2 then 1 else 0
  have toT:nonsing C⊆T:=by
    intro i mi
    change i∈D.group 0
    rw [←marked_group D hr]; exact (Finset.mem_filter.mp mi).1
  have len:J.card=7:=by rw [Finset.card_sdiff_of_subset toT,two,show T.card=9 from m]
  have fEq (i:Fin 57):E (x i,w i)=D.frequency i:=E.apply_symm_apply _
  have mtype (i:Fin 57) (mi:i∈T):marked C i:=
    (Finset.mem_filter.mp (show i∈selected C from (marked_group D hr).symm ▸ mi)).2
  have rG:D.frequency G.p=G.z:=D.frequency_good hr G (mtype _ (toT (gi ▸ mi)))
  have rH:D.frequency H.p=H.z:=D.frequency_good hr H (mtype _ (toT (hj ▸ mj)))
  have pG:(x G.p,w G.p)=(xy,0):=E.injective ((fEq _).trans (rG.trans eG.symm))
  have pH:(x H.p,w H.p)=(yy,0):=E.injective ((fEq _).trans (rH.trans eH.symm))
  have xG:x G.p=xy:=congrArg Prod.fst pG
  have xH:x H.p=yy:=congrArg Prod.fst pH
  have wG:w G.p=0:=congrArg Prod.snd pG
  have wH:w H.p=0:=congrArg Prod.snd pH
  have qr (i:Fin 57) (mi:i∈J):anis (x i)+hyp4 (w i)=0:=by
    have t:=Finset.mem_sdiff.mp mi
    have ht:halfBit (rep C i).val=0:=
      (Binary60.Low.bitCases _).resolve_right (fun q=>t.2 (Finset.mem_filter.mpr ⟨(marked_group D hr).symm ▸ t.1,q⟩))
    have h:=D.q_descends hk ev (by omega) (D.coords.symm (rep C i)).1 (D.coords.symm (rep C i)).2
    rw [show D.word (D.coords.symm (rep C i)).1 (D.coords.symm (rep C i)).2=rep C i from D.coords.apply_symm_apply _] at h
    exact (law _ _).symm.trans ((congrArg D.qBase (fEq i)).trans (h.symm.trans ht))
  have frnz (i:Fin 57) (mi:i∈J):(x i,w i)≠0:=fun r=>
    D.frequency_ne hf i (mtype _ (Finset.mem_sdiff.mp mi).1) (by rw [←fEq,r,map_zero])
  have eval (p:Word 2) (z:Word 4):(D.aConst (E (p,z)):ℤ)=
      ∑ i∈T,((qPair (x i) p+wPair (w i) z).val:ℤ):=by
    unfold aConst
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro i mi
    rw [D.phase_frequency i (mtype i mi),←fEq i,D.anis_split_pair ev E law]
  have Tsplit (f:Fin 57→ℤ) : (∑ i∈T,f i)=∑ i∈J,f i+f G.p+f H.p:=by
    have e:=Finset.sum_sdiff (f:=f) toT
    change (∑ i∈J,f i)+(∑ i∈nonsing C,f i)=_ at e
    rw [ns,Finset.sum_pair pair] at e
    rw [←e,add_assoc]
  have aswap (p q:Word 2):((D.aConst (E (p,0)):ℤ)+(D.aConst (E (q,0)):ℤ))=
      (∑ i∈T,(((qPair (x i) p).val:ℤ)+((qPair (x i) q).val:ℤ))) :=by
    rw [eval,eval,Finset.sum_add_distrib]
    have zz:∀ u:Word 4,wPair u 0=0:=by decide
    simp only [zz,add_zero]
  have cmin:3≤c:=by
    have a:=(G.a_cases (Or.inr m)).2 m
    have b:=(H.a_cases (Or.inr m)).2 m
    have p:=aswap xy yy
    rw [eG,eH,Tsplit] at p
    simp only [xG,xH] at p
    have p2:((D.aConst G.z:ℤ)+(D.aConst H.z:ℤ))=
       (∑ i∈J,(((qPair (x i) xy).val:ℤ)+((qPair (x i) yy).val:ℤ)))+2:=by
      have eq : ((qPair xy xy).val:ℤ)+(qPair xy yy).val=1 ∧
          ((qPair yy xy).val:ℤ)+(qPair yy yy).val=1 := by decide
      rw [eq.1,eq.2] at p
      omega
    rw [Finset.sum_add_distrib] at p2
    have bound:=Finset.sum_le_sum (s:=J) (fun i _=>axis_row (x i))
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,len,mul_one] at bound
    change _≤7+c at bound
    omega
  have total:(∑ y∈Omega4,(D.aConst (E (both2,y)):ℤ))=40-2*c:=by
    simp_rw [eval]
    rw [Finset.sum_comm,Tsplit]
    have row (i:Fin 57) (mi:i∈J): (∑ y∈Omega4,((qPair (x i) both2+wPair (w i) y).val:ℤ))=
        4-2*(if x i=both2 then 1 else 0):=by
      rw [count_row (x i) (w i) (frnz i mi) (qr i mi)]
      split <;> decide
    rw [Finset.sum_congr rfl row]
    simp only [xG,wG,xH,wH]
    have u : ∀ y∈Omega4,((qPair xy both2+wPair 0 y).val:ℤ)=1:=by
      intro y my; rw [(axes_omega y my).1]; decide
    have v : ∀ y∈Omega4,((qPair yy both2+wPair 0 y).val:ℤ)=1:=by
      intro y my; rw [(axes_omega y my).2]; decide
    rw [Finset.sum_congr rfl u,Finset.sum_congr rfl v]
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,len,omega_card,mul_one]
    change 7*4-2*c+6+6=_
    ring
  have allEven:∀ y,2∣D.aConst y:=(D.two_force_even hk hd ev hf hi top (by omega) hr (Or.inr m) (by omega)).2
  have massLaw (y:Word 4) (my:y∈Omega4):
      D.layerMass (E (both2,y))=(D.aConst (E (both2,y)):ℤ)-4:=by
    have h:=D.heights_plane hk ev (by omega) (E (both2,y))
    change 2*D.layerMass (E (both2,y))=_ at h
    rw [law,show anis both2=1 by decide,(Finset.mem_filter.mp my).2,show (1:F)+1=0 by decide,ZMod.val_zero,m] at h
    omega
  have sum:(∑ y∈Omega4,D.layerMass (E (both2,y)))=16-2*c:=by
    rw [Finset.sum_congr rfl massLaw,Finset.sum_sub_distrib,total,Finset.sum_const,nsmul_eq_mul,omega_card]
    ring
  refine ⟨G,H,E,eG,eH,gh,ns,law,by omega,?_⟩
  by_contra! no
  have b (y:Word 4) (my:y∈Omega4):2≤D.layerMass (E (both2,y)):=by
    have p:E (both2,y)≠0:=fun h=> (by decide : both2≠0) (congrArg Prod.fst (E.map_eq_zero_iff.mp h))
    have nn:0≤D.layerMass (E (both2,y)):=Finset.sum_nonneg (fun u _=>height_nonneg_word hd ev _
      (fun h=>p (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h))))
    have e:=allEven (E (both2,y))
    have k:=massLaw y my
    have n:=no y my
    omega
  have endsum:=Finset.sum_le_sum (s:=Omega4) b
  rw [Finset.sum_const,nsmul_eq_mul,omega_card,sum] at endsum
  omega
end Binary57.Chart
