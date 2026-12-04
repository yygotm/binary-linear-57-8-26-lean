import Binary57.FortyLocalCost
import Binary57.ScalarRootCosts
import Binary57.SecantCover
import Binary57.FiveFibres
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart Marks JointCheck EvenAux
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2450000

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem actual_high_cost (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:ℕ) (m_eq:D.nConst=m) (odd_m:m%2=1) (cap:∀ x:C,wt x.val≤42)
    (z:Word 6) (nz:z≠0) (v:ℕ) (sum:D.layerMass z=v)
    (roots rel:Fin 3→Fin 3) (known:∀ g:Fin 3,(rel g).val=D.ht 0 (threeDirections g))
    (per:(List.ofFn rel).Perm (List.ofFn roots)) :
    (cutLower m v (D.qBase z).val (∑ g:Fin 3,((D.halfMass z (threeDirections g):F).val)) roots:ℤ)≤
      ∑ g:Fin 3,D.loss z (threeDirections g) := by
  let bits (g:Fin 3):F:= (D.halfMass z (threeDirections g):F)
  let q:= (D.qBase z).val
  let odd:=∑ g:Fin 3,(bits g).val
  have ne (u:Word 2):D.word z u≠0:=fun p=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp p))
  choose h hh using fun u=>D.height_fin hk hd ev (by omega) (fun x=>(cap x).trans (by decide)) z u (ne u)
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
  have max3 (zero:q=0):t.last≤3:=by
    have eq:=D.ht_point hk ev (by omega) z (e 3)
    have w:=cap (D.word z (e 3))
    change (D.qBase z).val=0 at zero
    rw [←hh,zero,Nat.cast_zero] at eq
    change (h (e 3)).val≤3
    omega
  have rootOKs (k:Fin 4):rootOK v q roots t k:=by
    obtain ⟨j,on⟩:=active_bit (ne (e k))
    have lb:=actual_root_cost D hd ev z nz h hh e roots rel known per k j on
    have eq:=D.total_product_at hk ev hf hi br hr empty z nz (e k) j on
    rw [sum,←hh] at eq
    unfold rootOK
    rw [show t=sortedQuad h e from rfl]
    simp only [sorted_height]
    exact lb.trans_eq eq
  have first0 (qq:q=1 ∧ v+(m-1)/2≥9):t.first=0:=by
    have one:D.qBase z=1:=(ZMod.val_injective _) (qq.1.trans (by decide : (1:F).val=1).symm)
    have eq:=D.heights_plane hk ev (by omega) z
    change 2*D.layerMass z=_ at eq
    rw [sum,m_eq,one,ZMod.val_one] at eq
    have ar:(m:ℤ)=2*((m-1)/2:ℕ)+1:=by omega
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
  have parity (ve:v%2=0) (g:Fin 3):matchParity t (P g)=(bits g).val:=by
    rw [matchParity,←related,parity_min v (J g) (Jle g) (by omega),mod_two]
  have count (ve:v%2=0):(List.ofFn fun i:Fin 3=>matchParity t i).count 1=odd:=by
    let b (i:Fin 3):F:=bits (P.symm i)
    have e (i:Fin 3):matchParity t i=(b i).val:=by
      have x:=parity ve (P.symm i)
      rwa [P.apply_symm_apply] at x
    simp only [e,EvenAux.bit_count]
    exact Equiv.sum_comp P.symm (fun g=>(bits g).val)
  have quad:t∈cuts:=cut_mem t r.1 r.2.1 r.2.2
  have ok:cutsOK m v q odd roots t=true:=decide_eq_true ⟨tot,max3,first0,count,rootOKs⟩
  have lower:=cutLower_le m v q odd roots t quad ok
  have jcost:=joint_min_filter v J t ⟨P,related⟩ Jle
  rw [jcost] at lower
  have cap (g:Fin 3):((v-J g:ℕ):ℤ)=(v:ℤ)-J g:=Nat.cast_sub (Jle g)
  have up:(∑ g:Fin 3,(J g*(v-J g):ℕ):ℤ)=∑ g:Fin 3,D.loss z (threeDirections g):=by
    simp only [Nat.cast_sum,Nat.cast_mul,cap,eqJ,loss,sum]
  exact (Int.ofNat_le.mpr lower).trans_eq up

end Binary57.LocalPrices
