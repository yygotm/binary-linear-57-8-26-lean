import Binary57.ThreeEdgePath
import Binary57.IsotropicSplit
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic Isotropic
open scoped Classical BigOperators symmDiff
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

def bits (x:Word 5):Finset (Fin 5):=Finset.univ.filter (fun i=>x i≠0)
def fat (i:Fin 5):Word 5:=1+unit 5 i
def edge (i j:Fin 5):Word 5:=unit 5 i+unit 5 j

theorem bits_add (x y:Word 5):bits (x+y)=bits x ∆ bits y := by
  ext i
  simp only [bits,Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply,Finset.mem_symmDiff]
  exact (by decide : ∀ a b:F,a+b≠0↔(a≠0 ∧ ¬b≠0) ∨ (b≠0 ∧ ¬a≠0)) _ _

theorem bits_injective:Function.Injective bits:=by
  intro x y h
  funext i
  have z:=Finset.ext_iff.mp h i
  simp only [bits,Finset.mem_filter,Finset.mem_univ,true_and] at z
  exact (by decide : ∀ a b:F,(a≠0↔b≠0)→a=b) _ _ z

theorem bits_fat (i:Fin 5):bits (fat i)=Finset.univ.erase i:=by
  ext j
  by_cases z:j=i <;> simp [z,fat,bits,unit,Pi.single_apply,show (1:F)+1=0 by decide]

theorem bits_edge {i j:Fin 5} (ne:i≠j):bits (edge i j)={i,j}:=by
  rw [edge,bits_add]
  have only (i:Fin 5):bits (unit 5 i)={i}:=by ext t; simp [bits,unit,Pi.single_apply]
  rw [only,only]
  ext t
  simp only [Finset.mem_symmDiff,Finset.mem_singleton,Finset.mem_insert]
  have ex:¬(t=i ∧ t=j):=fun h=>ne (h.1.symm.trans h.2)
  tauto

theorem full_of_four {x:Word 5} (size:wt x=4):∃ i:Fin 5,x=fat i := by
  have v:(Finset.univ \ bits x).card=1:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    change 5-wt x=1
    omega
  obtain ⟨i,hi⟩:=Finset.card_eq_one.mp v
  refine ⟨i,bits_injective ?_⟩
  rw [bits_fat]
  ext j
  have h:=Finset.ext_iff.mp hi j
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_singleton] at h
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

theorem full_add (i j:Fin 5) (ij:i≠j):bits (fat i+fat j)={i,j}:=by
  rw [bits_add,bits_fat,bits_fat]
  ext t
  simp only [Finset.mem_symmDiff,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_insert,Finset.mem_singleton]
  have ex:¬(t=i ∧ t=j):=fun h=>ij (h.1.symm.trans h.2)
  tauto

theorem frame_edges (S:Finset (Word 5)) (card:S.card=5)
    (sum:(∑ x∈S,x)=0) (even:∀ x∈S,2∣wt x) (nz:∀ x∈S,x≠0)
    (fours:(S.filter (fun x=>wt x=4)).card=2) :
    ∃ i j a b:Fin 5,(i≠j ∧ a≠b ∧ a≠i ∧ a≠j ∧ b≠i ∧ b≠j) ∧
      S={fat i,fat j,edge i a,edge j b,edge a b} := by
  let H:=S.filter (fun x=>wt x=4)
  let L:=S\H
  have hs:H⊆S:=Finset.filter_subset _ _
  have l3:L.card=3:=by rw [Finset.card_sdiff_of_subset hs,card,fours]
  obtain ⟨f,g,fg,hfg⟩:=Finset.card_eq_two.mp fours
  change H={f,g} at hfg
  obtain ⟨u,v,w,uv,uw,vw,huvw⟩:=Finset.card_eq_three.mp l3
  have weight (x:Word 5) (hx:x∈L):wt x=2:=by
    have xs: x∈S:=(Finset.mem_sdiff.mp hx).1
    have B:wt x≤5:=Finset.card_le_univ _
    have v:=even x xs
    have nn:wt x≠0:=fun e=>nz x xs (hammingNorm_eq_zero.mp e)
    have no4:wt x≠4:=fun e=>(Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨xs,e⟩)
    omega
  have f4:wt f=4:=by
    have t:f∈H:=hfg.symm ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_filter.mp t).2
  have g4:wt g=4:=by
    have t:g∈H:=hfg.symm ▸ (by simp : g∈({f,g}:Finset (Word 5)))
    exact (Finset.mem_filter.mp t).2
  obtain ⟨i,fi⟩:=full_of_four f4
  obtain ⟨j,gj⟩:=full_of_four g4
  have ij:i≠j:=fun h=>fg (fi.trans (h.symm ▸ gj.symm))
  have ls:(∑ x∈L,x)+(∑ x∈H,x)=∑ x∈S,x:=Finset.sum_sdiff hs
  rw [hfg,huvw,Finset.sum_pair fg,
    Finset.sum_insert (show u∉({v,w}:Finset (Word 5)) by simpa using ⟨uv,uw⟩),
    Finset.sum_pair vw,sum,fi,gj] at ls
  have add:(u+v)+w=fat i+fat j:=(add_eq_zero_iff_eq _ _).mp (by simpa only [add_assoc] using ls)
  have r:(bits u ∆ bits v) ∆ bits w={i,j}:=by rw [←bits_add,←bits_add,add,full_add i j ij]
  have mu:bits u≠bits v:=fun h=>uv (bits_injective h)
  have mv:bits u≠bits w:=fun h=>uw (bits_injective h)
  have mw:bits v≠bits w:=fun h=>vw (bits_injective h)
  have twoA:(bits u).card=2:=weight u (huvw.symm ▸ Finset.mem_insert_self _ _)
  have twoB:(bits v).card=2:=weight v (huvw.symm ▸ (by simp : v∈({u,v,w}:Finset (Word 5))))
  have twoC:(bits w).card=2:=weight w (huvw.symm ▸ (by simp : w∈({u,v,w}:Finset (Word 5))))
  obtain ⟨a,b,ab,ai,aj,bi,bj,perm⟩:=GraphPath.three_edge_path _ _ _ i j ij twoA twoB twoC mu mv mw r
  let listA:List (Word 5):=[u,v,w]
  let listB:List (Word 5):=[edge i a,edge j b,edge a b]
  have ls:List.Perm (listA.map bits) (listB.map bits):=by
    simpa only [listA,listB,List.map_cons,List.map_nil,bits_edge ai.symm,bits_edge bj.symm,bits_edge ab] using perm
  have hl:(L: Set (Word 5))=↑(({edge i a,edge j b,edge a b}:Finset (Word 5))):=by
    ext x
    have eq: x∈listA↔x∈listB:=by
      constructor
      · intro t
        obtain ⟨y,my,e⟩:=List.mem_map.mp (ls.mem_iff.mp (List.mem_map.mpr ⟨x,t,rfl⟩))
        rwa [bits_injective e] at my
      · intro t
        obtain ⟨y,my,e⟩:=List.mem_map.mp (ls.mem_iff.mpr (List.mem_map.mpr ⟨x,t,rfl⟩))
        rwa [bits_injective e] at my
    simpa only [huvw,Finset.mem_coe,listA,listB,List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false,
      Finset.mem_insert,Finset.mem_singleton] using eq
  have e:H∪L=S:=Finset.union_sdiff_of_subset hs
  rw [hfg,fi,gj,show L={edge i a,edge j b,edge a b} from Finset.coe_injective hl] at e
  exact ⟨i,j,a,b,⟨ij,ab,ai,aj,bi,bj⟩,by
    rw [←e]
    ext x
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto⟩

end Binary57.FiveFrame
