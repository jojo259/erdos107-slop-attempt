import Exchange
import ChainPaths
import ES7PacketSemantics

namespace ES79

open ES8Geometry ES8BalancedGeometry ES8ActualRanks ES8BaekGeometry ES8Subset
open ES7Geometry ES7Residual ES7ThreeChain PathEncoding

theorem chain_push {old new : Turn} {color : Bool} {points : List ℕ} (f : ℕ → ℕ)
    (ordered : ∀ a ∈ points, ∀ b ∈ points, a < b → f a < f b)
    (same : ∀ a ∈ points, ∀ b ∈ points, ∀ d ∈ points, old a b d = new (f a) (f b) (f d))
    (chain : Chain old color points) : Chain new color (points.map f) := by
  constructor
  · apply List.Pairwise.isChain
    apply List.pairwise_map.mpr
    exact chain.1.pairwise.imp_of_mem fun {a b} ha hb ab => ordered a ha b hb ab
  · apply chain3_map _ _ f points _ chain.2
    intro a ha b hb d hd col
    change old a b d = color at col
    change new (f a) (f b) (f d) = color
    rwa [← same a ha b hb d hd]

structure ExchangeFrame (n : ℕ) (core : Finset ℕ) (s q r u v t : ℕ) where
  label : ℕ → ℕ
  order : ∀ a b, a < b → b < 15 → label a < label b
  bounded : ∀ a, a < 15 → label a < n
  old : ∀ a, a < 9 → label a ∈ core
  start : label 9 = s
  second : label 10 = q
  third : label 11 = r
  fourth : label 12 = u
  fifth : label 13 = v
  last : label 14 = t

section FrameProof

variable {n s q r u v t : ℕ} {c : Configuration n} {core : Finset ℕ}

noncomputable abbrev ExchangeFrame.turn (f : ExchangeFrame n core s q r u v t) : Turn :=
  fun a b d => c.cup (f.label a) (f.label b) (f.label d)

theorem ExchangeFrame.push (f : ExchangeFrame n core s q r u v t)
    {color : Bool} {points : List ℕ} (inside : ∀ p ∈ points, p < 15)
    (chain : Chain (f.turn (c := c)) color points) : Chain c.cup color (points.map f.label) :=
  chain_push f.label (fun a _ b hb ab => f.order a b ab (inside b hb))
    (fun _ _ _ _ _ _ => rfl) chain

theorem path_model_of_frame (f : ExchangeFrame n core s q r u v t)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point))
    (noSix : ¬ChainOn c.cup true 6 core) (noFive : ¬ChainOn c.cup false 5 (insert s core))
    (outgoing : Chain c.cup true [s,q,r,u,v,t])
    (witnesses : ∀ color, ∃ points ∈ witnessChoices color,
      signedTurns (f.turn (c := c)) color (points ++ [witnessEnd color])) : Model (f.turn (c := c)) := by
  have out := outgoing
  simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig] at out
  obtain ⟨sq, sqr, qr, qru, ru, ruv, uv, uvt, vt⟩ := out
  have tn : t < n := f.last ▸ f.bounded 14 (by decide)
  have outBound : [s,q,r,u,v,t].In (Finset.range n) := by
    intro a ha
    simp at ha
    exact Finset.mem_range.mpr (by omega)
  have outAll := cup_list_all c [s,q,r,u,v,t] outBound outgoing
  have preTurn (a : ℕ) (ha : a < 9) : c.cup (f.label a) s q = false := by
    have as' : f.label a < s := by simpa only [f.start] using f.order a 9 ha (by decide)
    cases h : c.cup (f.label a) s q with
    | false => rfl
    | true =>
      exfalso
      apply noHept
      apply hasNCup_heptagon c
      apply chainOn_cup.mp
      refine ⟨[f.label a,s,q,r,u,v,t], ?_, rfl, ?_⟩
      · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
        exact ⟨as',h,sq,sqr,qr,qru,ru,ruv,uv,uvt,vt⟩
      · intro p hp
        simp at hp
        exact Finset.mem_range.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, witnesses⟩
  · intro a b d e i j k ab bd de en ij jk kn color left right
    have h1 := ES7PacketSemantics.fan c (f.order a b ab (by omega))
      (f.order b d bd (by omega)) (f.order d e de en) (f.bounded e en)
    have h2 := ES8ThreeChain.four c (f.order a b ab (by omega))
      (f.order b d bd (by omega)) (f.order d e de en) (f.bounded e en)
    have fanFalse := h1 false
    have fanTrue := h1 true
    have fourFalse := h2 false
    have fourTrue := h2 true
    clear h1 h2
    interval_cases k <;> interval_cases j <;> interval_cases i <;>
      simp [PathEncoding.packet, checkedTurn, ExchangeFrame.turn] at left right ⊢ <;>
      cases hX : c.cup (f.label a) (f.label b) (f.label d) <;>
      cases hY : c.cup (f.label a) (f.label b) (f.label e) <;>
      cases hZ : c.cup (f.label a) (f.label d) (f.label e) <;>
      cases hW : c.cup (f.label b) (f.label d) (f.label e) <;>
      cases color <;> simp_all
  · intro a b d ar ab bd dn
    have mem (a : ℕ) (lower : 9 ≤ a) (upper : a < 15) : f.label a ∈ [s,q,r,u,v,t] := by
      interval_cases a <;> simp [f.start,f.second,f.third,f.fourth,f.fifth,f.last]
    change c.cup (f.label a) (f.label b) (f.label d) = true
    apply (cup_sign c _ _ _ (f.bounded _ (by omega)) (f.bounded _ (by omega)) (f.bounded _ dn)).mpr
    exact outAll _ (mem a ar (by omega)) _ (mem b (by omega) (by omega)) _ (mem d (by omega) dn)
      (f.order a b ab (by omega)) (f.order b d bd dn)
  · intro a ha
    simpa only [ExchangeFrame.turn,f.start,f.second] using preTurn a ha
  · intro a b ab bn turn
    have aq : f.label a < q := by
      simpa only [f.second] using f.order a 10 (by omega : a < 10) (by decide)
    have aqr : c.cup (f.label a) q r = true := by
      simpa only [ExchangeFrame.turn,f.second,f.third] using turn
    have fullCup : Chain c.cup true [f.label a,q,r,u,v,t] := by
      simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
      exact ⟨aq,aqr,qr,qru,ru,ruv,uv,uvt,vt⟩
    change c.cup (f.label a) (f.label b) (f.label 14) = true
    rw [f.last]
    cases bTurn : c.cup (f.label a) (f.label b) t with
    | true => rfl
    | false =>
      have beforeLast : f.label b < t := by
        simpa only [f.last] using f.order b 14 (by omega : b < 14) (by decide)
      exact False.elim (noHept (cup6_cap3 c _ q r u v t _ fullCup
        (f.order a b ab (by omega)) beforeLast bTurn tn))
  · intro color a i j jn path
    obtain ⟨middle,chain,len,below⟩ := realize_path path
    have localBound (p : ℕ) (hp : p ∈ a :: middle ++ [i,j]) : p < 15 :=
      (below p hp).trans_lt jn
    have realChain := f.push localBound chain
    have inside : ((a :: middle ++ [i,j]).map f.label).In (Finset.range n) := by
      intro p hp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      exact Finset.mem_range.mpr (f.bounded b (localBound b hb))
    cases color
    · exact noSixCap (chainOn_cap.mp ⟨_,realChain,by simpa [pathLimit] using len,inside⟩)
    · exact noHept (hasNCup_heptagon c (chainOn_cup.mp
        ⟨_,realChain,by simpa [pathLimit] using len,inside⟩))
  · intro a i j jn path
    obtain ⟨middle,chain,len,below⟩ := realize_path path
    have realChain := f.push (fun p hp => (below p hp).trans_lt (by omega)) chain
    apply noFive
    refine ⟨_,realChain,by simpa using len,?_⟩
    intro p hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    have h := below b hb
    by_cases bn : b < 9
    · exact Finset.mem_insert_of_mem (f.old b bn)
    · have eq : b = 9 := by omega
      subst b
      simpa [f.start] using (Finset.mem_insert_self s core)
  · intro a i j pos path
    obtain ⟨middle,chain,len,below⟩ := realize_path path
    have jn : j < 15 := by omega
    have realChain := f.push (fun p hp => (below p hp).trans_lt jn) chain
    rcases pos with old | ⟨an,rfl⟩
    · apply noSix
      exact ⟨_,realChain,by simpa using len,fun p hp => by
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
        exact f.old b ((below b hb).trans_lt old)⟩
    · have realLen : ((a :: middle ++ [i,10]).map f.label).length = 6 := by simpa using len
      obtain ⟨a',b',d',e',v',t',eq⟩ := six_list realChain realLen
      have first : a' = f.label a := by simpa using congrArg List.head? eq.symm
      have last : t' = q := by simpa [f.second] using congrArg List.getLast? eq.symm
      rw [eq,first,last] at realChain
      have as' : f.label a < s := by simpa only [f.start] using f.order a 9 an (by decide)
      exact noHept (cup6_cap3 c _ b' d' e' v' q s realChain as' sq (preTurn a an) (by omega))

end FrameProof

end ES79
