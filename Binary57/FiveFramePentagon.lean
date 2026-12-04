import Binary57.FiveFrameRelabel
import Mathlib.Algebra.CharP.Pi
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic Isotropic
open scoped Classical BigOperators symmDiff
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def pentagon : Finset (Word 5):={edge 0 2,edge 1 2,edge 0 3,edge 1 4,edge 3 4}
def cycle5 : Finset (Word 5):={edge 0 1,edge 1 2,edge 2 3,edge 3 4,edge 4 0}

private theorem bit_sum (S:Finset (Word 5)) (i:Fin 5):
    ((S.filter (fun x=>i∈bits x)).card:F)=(∑ x∈S,x) i:=by
  simp only [bits,Finset.mem_filter,Finset.mem_univ,true_and,Finset.card_filter,apply_ite,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_apply]
  refine Finset.sum_congr rfl (fun x _=>?_ )
  exact (by decide : ∀ b:F,(if b≠0 then (1:F) else 0)=b) _

private theorem degree_two (S:Finset (Word 5)) (card:S.card=5)
    (sum:(∑ x∈S,x)=0) (wt2:∀ x∈S,wt x=2):
    ∃ i:Fin 5,(S.filter (fun x=>i∈bits x)).card=2:=by
  let deg (i:Fin 5):ℕ:=(S.filter (fun x=>i∈bits x)).card
  have parity (i:Fin 5):2∣deg i:=by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (deg i:F)=0
    rw [bit_sum,sum]
    rfl
  have total:(∑ i,deg i)=10:=by
    simp only [deg,Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [←Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    have eq : ∀ x∈S,(bits x).card=2:=wt2
    rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,card]
    decide
  by_contra! h
  have v (i:Fin 5):4∣deg i:=by
    have up:deg i≤5:=(Finset.card_filter_le _ _).trans (le_of_eq card)
    have m:=parity i
    have n:deg i≠2:=h i
    omega
  exact (by decide : ¬4∣10) (total ▸ Finset.dvd_sum (fun i _=>v i))

theorem normalize_pentagon (S:Finset (Word 5)) (card:S.card=5)
    (sum:(∑ x∈S,x)=0) (wt2:∀ x∈S,wt x=2):
    ∃ e:Equiv.Perm (Fin 5),cycle5.image (rename e)=S :=by
  obtain ⟨i,h⟩:=degree_two S card sum wt2
  let I:=S.filter (fun x=>i∈bits x)
  let J:=S\I
  obtain ⟨A,B,ab,Iab⟩:=Finset.card_eq_two.mp h
  change I={A,B} at Iab
  have sub:I⊆S:=Finset.filter_subset _ _
  have jc:J.card=3:=by rw [Finset.card_sdiff_of_subset sub,card,h]
  have ma:A∈I:=Iab.symm ▸ Finset.mem_insert_self _ _
  have mb:B∈I:=Iab.symm ▸ (by simp : B∈({A,B}:Finset (Word 5)))
  have neighbor (x:Word 5) (hx:x∈I):∃ j:Fin 5,j≠i ∧ x=edge i j:=by
    obtain ⟨u,v,uv,r⟩:=Finset.card_eq_two.mp (wt2 x (sub hx))
    change bits x={u,v} at r
    have mi:i∈bits x:=(Finset.mem_filter.mp hx).2
    rw [r,Finset.mem_insert,Finset.mem_singleton] at mi
    rcases mi with rfl|rfl
    · exact ⟨v,uv.symm,bits_injective (r.trans (bits_edge uv).symm)⟩
    · exact ⟨u,uv,bits_injective (r.trans ((bits_edge uv.symm).trans (Finset.pair_comm _ _)).symm)⟩
  obtain ⟨x,xi,ax⟩:=neighbor A ma
  obtain ⟨y,yi,by'⟩:=neighbor B mb
  have xy:x≠y:=fun e=>ab (ax.trans ((congrArg (edge i) e).trans by'.symm))
  obtain ⟨U,V,W,uv,uw,vw,Juvw⟩:=Finset.card_eq_three.mp jc
  have mu:U∈J:=Juvw.symm ▸ Finset.mem_insert_self _ _
  have mv:V∈J:=Juvw.symm ▸ (by simp : V∈({U,V,W}:Finset (Word 5)))
  have mw:W∈J:=Juvw.symm ▸ (by simp : W∈({U,V,W}:Finset (Word 5)))
  have vnot (Z:Word 5) (hz:Z∈J):i∉bits Z:=fun nz=>
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,nz⟩)
  have jSum:=Finset.sum_sdiff (f:=id) sub
  change (∑ x∈J,x)+(∑ x∈I,x)=∑ x∈S,x at jSum
  rw [Iab,Juvw,Finset.sum_insert (show U∉({V,W}:Finset (Word 5)) by simp [uv,uw]),
    Finset.sum_pair vw,Finset.sum_pair ab,sum,ax,by'] at jSum
  have ae:edge i x+edge i y=edge x y:=by
    have t:unit 5 i+unit 5 i=0:=CharTwo.add_self_eq_zero _
    unfold edge
    calc
      _=(unit 5 i+unit 5 i)+(unit 5 x+unit 5 y):=by abel
      _=_:=by rw [t,zero_add]
  rw [ae] at jSum
  have d:U+V+W=edge x y:=(add_eq_zero_iff_eq _ _).mp (by simpa only [add_assoc] using jSum)
  have graph:(bits U ∆ bits V) ∆ bits W={x,y}:=by rw [←bits_add,←bits_add,d,bits_edge xy]
  obtain ⟨a,b,ab',ax',ay,bx,by'',perm⟩:=GraphPath.three_edge_path _ _ _ x y xy
    (wt2 U (Finset.mem_sdiff.mp mu).1) (wt2 V (Finset.mem_sdiff.mp mv).1)
    (wt2 W (Finset.mem_sdiff.mp mw).1)
    (fun e=>uv (bits_injective e)) (fun e=>uw (bits_injective e)) (fun e=>vw (bits_injective e)) graph
  have avoid (E:Finset (Fin 5)) (mem:E∈([{x,a},{y,b},{a,b}]:List (Finset (Fin 5)))):i∉E:=by
    have old:=perm.mem_iff.mpr mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at old
    rcases old with rfl|rfl|rfl
    · exact vnot U mu
    · exact vnot V mv
    · exact vnot W mw
  have ai:a≠i:=fun z=>avoid {x,a} (by simp) (by simp [z])
  have bi:b≠i:=fun z=>avoid {y,b} (by simp) (by simp [z])
  obtain ⟨e,x0,y1,a2,b3⟩:=relabel_four x y a b xy ab' ax' ay bx by''
  have i4:e 4=i:=by
    obtain ⟨j,hj⟩:=e.surjective i
    have j4:j=4:=by
      fin_cases j
      · exact (xi (x0.symm.trans hj)).elim
      · exact (yi (y1.symm.trans hj)).elim
      · exact (ai (a2.symm.trans hj)).elim
      · exact (bi (b3.symm.trans hj)).elim
      · rfl
    rwa [j4] at hj
  let L:List (Word 5):=[U,V,W]
  let K:List (Word 5):=[edge x a,edge y b,edge a b]
  change List.Perm [bits U,bits V,bits W] [{x,a},{y,b},{a,b}] at perm
  have eq:List.Perm (L.map bits) (K.map bits):=by
    simpa only [L,K,List.map_cons,List.map_nil,bits_edge ax'.symm,bits_edge by''.symm,bits_edge ab'] using perm
  have J' : J={edge x a,edge y b,edge a b}:=by
    ext t
    have m: t∈L ↔ t∈K:=by
      constructor
      · intro p
        obtain ⟨u,hu,eu⟩:=List.mem_map.mp (eq.mem_iff.mp (List.mem_map.mpr ⟨t,p,rfl⟩))
        exact bits_injective eu ▸ hu
      · intro p
        obtain ⟨u,hu,eu⟩:=List.mem_map.mp (eq.mem_iff.mpr (List.mem_map.mpr ⟨t,p,rfl⟩))
        exact bits_injective eu ▸ hu
    simpa only [Juvw,L,K,List.mem_cons,List.mem_nil_iff,or_false,Finset.mem_insert,Finset.mem_singleton] using m
  let perm5:Equiv.Perm (Fin 5):=Equiv.ofBijective (![4,0,2,3,1]:Fin 5→Fin 5) (by decide)
  refine ⟨perm5.trans e,?_⟩
  have t0:(perm5.trans e) 0=i:=i4
  have t1:(perm5.trans e) 1=x:=x0
  have t2:(perm5.trans e) 2=a:=a2
  have t3:(perm5.trans e) 3=b:=b3
  have t4:(perm5.trans e) 4=y:=y1
  have edge_symm (x y:Fin 5):edge x y=edge y x:=add_comm _ _
  rw [←Finset.union_sdiff_of_subset sub,←show J=S\I from rfl,Iab,J',ax,by']
  simp only [cycle5,Finset.image_insert,Finset.image_singleton,rename_edge,t0,t1,t2,t3,t4]
  rw [edge_symm b y,edge_symm y i]
  ext t
  simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
  tauto

end Binary57.FiveFrame
