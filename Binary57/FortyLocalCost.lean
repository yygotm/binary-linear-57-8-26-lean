import Binary57.EvenAuxPrice
import Binary57.EvenLossExcess
import Binary57.SecantCover
import Binary57.SingularProduct
import Binary57.FiveFibres
namespace Binary57.LocalPrices.EvenAux
open Binary58 BinaryBasics CodeArithmetic Marks Chart JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

theorem bit_count (b:Fin 3→F):
    (List.ofFn (fun i=>(b i).val)).count 1=∑ i:Fin 3,(b i).val :=
  (by decide +kernel : ∀ b:Fin 3→F,(List.ofFn (fun i=>(b i).val)).count 1=∑ i:Fin 3,(b i).val) b

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem even_local_cost (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (top:∀ x:C,wt x.val≤44)
    (z:Word 6) (nz:z≠0) (v:ℕ) (sum:D.layerMass z=v) (s6:v≤6) (ve:v%2=0) :
    let bits (g:Fin 3):F:= (D.halfMass z (threeDirections g):F)
    (evalLow v (D.qBase z).val (∑ g:Fin 3,(bits g).val):ℤ)≤
      ∑ g:Fin 3,D.loss z (threeDirections g) := by
  dsimp only
  let bits (g:Fin 3):F:= (D.halfMass z (threeDirections g):F)
  let q:= (D.qBase z).val
  let odd:=∑ g:Fin 3,(bits g).val
  have ne (u:Word 2):D.word z u≠0:=fun p=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp p))
  choose h hh using fun u=>D.height_fin hk hd ev (by omega) top z u (ne u)
  obtain ⟨e,r⟩:=local_order h
  let t:=sortedQuad h e
  have tot:t.sum=v:=by
    rw [quad_sum]
    exact_mod_cast (show (∑ x:Word 2,((h x).val:ℤ))=(v:ℤ) from by simpa only [hh,layerMass] using sum)
  let J (g:Fin 3):ℕ := ∑ x:Word 2,if dot (threeDirections g) x=1 then (h x).val else 0
  have eqJ (g:Fin 3):(J g:ℤ)=D.halfMass z (threeDirections g):=by
    unfold J halfMass
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,hh]
  have Jle (g:Fin 3):J g≤v:=by
    have a:=D.half_bounds hd ev z nz (threeDirections g)
    rw [←eqJ,sum] at a
    exact_mod_cast a.2
  obtain ⟨P,hp⟩:=all_group_min h e
  have related : ∀ g:Fin 3,min (J g) (v-J g)=minPair t (P g):=by
    intro g
    have ex:=hp g
    dsimp only at ex
    change min (J g) (t.sum-J g)=minPair t (P g) at ex
    rwa [tot] at ex
  have max4 : 9*t.last≤22+4*q+2*v:=by
    obtain ⟨j,hj⟩:=active_bit (ne (e 3))
    have aa:=D.total_product_at hk ev hf hi br hr empty z nz (e 3) j hj
    have bb:=product_nonneg hd ev (D.word z (e 3)) j hj
    rw [sum,←hh] at aa
    change 9*(h (e 3)).val≤22+4*q+2*v
    omega
  have first0 (qq:q=1 ∧ 3≤v):t.first=0:=by
    have one:D.qBase z=1:=(ZMod.val_injective _) (qq.1.trans (by decide : (1:F).val=1).symm)
    have eq:=D.heights_plane hk ev (by omega) z
    change 2*D.layerMass z=_ at eq
    rw [sum,m,one,ZMod.val_one] at eq
    obtain ⟨u,u0⟩:=D.high_nonsingular_zero hk hd ev hi hr br empty z one (by omega)
    obtain ⟨i,rfl⟩:=e.surjective u
    have hz:h (e i)=0:=by
      apply Fin.ext
      have f:=hh (e i)
      rw [u0] at f
      omega
    have lr: t.1≤h (e i):=by
      fin_cases i
      · exact le_rfl
      · exact r.1
      · exact r.1.trans r.2.1
      · exact r.1.trans (r.2.1.trans r.2.2)
    rw [hz] at lr
    change t.1.val=0
    have lo:t.1.val≤0:=lr
    omega
  have mod_two (g:Fin 3):(J g)%2=(bits g).val:=by
    have p:(((D.halfMass z (threeDirections g):F).val:ℕ):ℤ)=D.halfMass z (threeDirections g)%2:=ZMod.val_intCast _
    have p':((bits g).val:ℤ)=(J g:ℤ)%2:=p.trans (congrArg (fun x:ℤ=>x%2) (eqJ g).symm)
    exact_mod_cast p'.symm
  have parity (g:Fin 3):matchParity t (P g)=(bits g).val:=by
    rw [matchParity,←related,parity_min v (J g) (Jle g) (by omega),mod_two]
  have count:(List.ofFn fun i:Fin 3=>matchParity t i).count 1=odd:=by
    let b (i:Fin 3):F:=bits (P.symm i)
    have e (i:Fin 3):matchParity t i=(b i).val:=by
      have x:=parity (P.symm i)
      rwa [P.apply_symm_apply] at x
    simp only [e,bit_count]
    exact Equiv.sum_comp P.symm (fun g=>(bits g).val)
  have quad:t∈cuts:=cut_mem t r.1 r.2.1 r.2.2
  have ok:admissible v q odd t=true:=decide_eq_true ⟨tot,max4,first0,count⟩
  have sz : odd=0 ∨ odd=2 := by
    have eq:bits 0+bits 1+bits 2=0:=by
      let model:MassModel D D.layerMass:=⟨LinearEquiv.refl F _,fun _ _=>rfl⟩
      exact three_bits model z
    have fact : ∀ a b c:F,a+b+c=0→a.val+b.val+c.val=0 ∨ a.val+b.val+c.val=2:=by decide
    unfold odd
    rw [Fin.sum_univ_three]
    exact fact _ _ _ eq
  have v' : q≤1 := Nat.le_of_lt_succ (ZMod.val_lt _)
  have lower:=bound_from_table v q odd s6 ve v' sz t quad ok
  have jcost:=joint_min_filter v J t ⟨P,related⟩ Jle
  rw [jcost] at lower
  have cap (g:Fin 3):((v-J g:ℕ):ℤ)=(v:ℤ)-J g:=Nat.cast_sub (Jle g)
  have up:(∑ g:Fin 3,(J g*(v-J g):ℕ):ℤ)=∑ g:Fin 3,D.loss z (threeDirections g):=by
    simp only [Nat.cast_sum,Nat.cast_mul,cap,eqJ,loss,sum]
  exact (Int.ofNat_le.mpr lower).trans_eq up

end Binary57.LocalPrices.EvenAux
