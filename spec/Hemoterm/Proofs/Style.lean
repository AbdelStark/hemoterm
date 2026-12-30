import Hemoterm.Term
import Hemoterm.Emit

namespace Hemoterm

open Hemoterm.Style

def simpleAttr (n : Nat) : Bool :=
  n == 1 || n == 2 || n == 3 || n == 4 || n == 7 || n == 9

def orAttr (attrs code : Nat) : Nat :=
  if code = 1 then attrs ||| boldBit
  else if code = 2 then attrs ||| dimBit
  else if code = 3 then attrs ||| italicBit
  else if code = 4 then attrs ||| underlineBit
  else if code = 7 then attrs ||| reverseBit
  else if code = 9 then attrs ||| strikeBit
  else attrs

def applyAttrCodes (attrs : Nat) : List Nat → Nat
  | [] => attrs
  | code :: rest => applyAttrCodes (orAttr attrs code) rest

def attrStep (src dst : Nat) : Bool :=
  let reset := lostAttr src dst
  let origin := if reset then 0 else src
  applyAttrCodes origin (addedAttrs origin dst) == dst

theorem attrStep_all :
    (List.range 64).all (fun src => (List.range 64).all (fun dst => attrStep src dst)) = true := by
  decide

theorem attrStep_ok (src dst : Nat) (hs : src ≤ 63) (hd : dst ≤ 63) :
    attrStep src dst = true := by
  have hall := attrStep_all
  have hsrc : src ∈ List.range 64 := List.mem_range.mpr (Nat.lt_succ_of_le hs)
  have hdst : dst ∈ List.range 64 := List.mem_range.mpr (Nat.lt_succ_of_le hd)
  have hrow := (List.all_eq_true.mp hall) src hsrc
  exact (List.all_eq_true.mp hrow) dst hdst

theorem applySgr_attr (pen : Style) (code : Nat) (rest : List Nat)
    (h : simpleAttr code = true) :
    applySgr pen (code :: rest) = applySgr { pen with attrs := orAttr pen.attrs code } rest := by
  unfold simpleAttr at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · subst h; simp [applySgr, orAttr, boldBit]
  · subst h; simp [applySgr, orAttr, dimBit]
  · subst h; simp [applySgr, orAttr, italicBit]
  · subst h; simp [applySgr, orAttr, underlineBit]
  · subst h; simp [applySgr, orAttr, reverseBit]
  · subst h; simp [applySgr, orAttr, strikeBit]

def attrEntry (src dst : Nat) (pair : Nat × Nat) : Option Nat :=
  if dst &&& pair.1 != 0 && src &&& pair.1 == 0 then some pair.2 else none

theorem mem_filter_attr (src dst code bit n : Nat) (rest : List (Nat × Nat))
    (h : code ∈ List.filterMap (attrEntry src dst) ((bit, n) :: rest)) :
    code = n ∨ code ∈ List.filterMap (attrEntry src dst) rest := by
  rw [List.filterMap_cons] at h
  cases hentry : attrEntry src dst (bit, n) with
  | none =>
    rw [hentry] at h
    exact Or.inr h
  | some m =>
    rw [hentry] at h
    have hm : m = n := by
      unfold attrEntry at hentry
      split at hentry
      · cases hentry
        rfl
      · cases hentry
    rw [List.mem_cons] at h
    cases h with
    | inl h => exact Or.inl (h.trans hm)
    | inr h => exact Or.inr h

theorem mem_addedAttrs (src dst code : Nat) (h : code ∈ addedAttrs src dst) :
    simpleAttr code = true := by
  unfold addedAttrs attrTable at h
  change code ∈ List.filterMap (attrEntry src dst)
      ((boldBit, 1) :: (dimBit, 2) :: (italicBit, 3) :: (underlineBit, 4) ::
        (reverseBit, 7) :: (strikeBit, 9) :: []) at h
  rcases mem_filter_attr src dst code boldBit 1 _ h with h1 | h
  · subst h1; simp [simpleAttr]
  · rcases mem_filter_attr src dst code dimBit 2 _ h with h2 | h
    · subst h2; simp [simpleAttr]
    · rcases mem_filter_attr src dst code italicBit 3 _ h with h3 | h
      · subst h3; simp [simpleAttr]
      · rcases mem_filter_attr src dst code underlineBit 4 _ h with h4 | h
        · subst h4; simp [simpleAttr]
        · rcases mem_filter_attr src dst code reverseBit 7 _ h with h7 | h
          · subst h7; simp [simpleAttr]
          · rcases mem_filter_attr src dst code strikeBit 9 _ h with h9 | h
            · subst h9; simp [simpleAttr]
            · simp [List.filterMap] at h

theorem addedAttrs_simple (src dst : Nat) :
    (addedAttrs src dst).all simpleAttr = true := by
  apply List.all_eq_true.mpr
  intro code h
  exact mem_addedAttrs src dst code h

theorem applySgr_attrCodes (pen : Style) (codes rest : List Nat)
    (h : codes.all simpleAttr = true) :
    applySgr pen (codes ++ rest) =
      applySgr { pen with attrs := applyAttrCodes pen.attrs codes } rest := by
  induction codes generalizing pen with
  | nil =>
    simp [applyAttrCodes]
  | cons code codes ih =>
    have hcode : simpleAttr code = true := (List.all_eq_true.mp h) code (by simp)
    have hrest : codes.all simpleAttr = true :=
      List.all_eq_true.mpr fun n hn => (List.all_eq_true.mp h) n (List.mem_cons_of_mem _ hn)
    simp [List.cons_append, applySgr_attr pen code (codes ++ rest) hcode]
    simpa [applyAttrCodes] using ih { pen with attrs := orAttr pen.attrs code } hrest

theorem applySgr_reset_cons (pen : Style) (rest : List Nat) :
    applySgr pen (0 :: rest) = applySgr defaultStyle rest := by
  simp [applySgr]

theorem applySgr_fg_default (pen : Style) (rest : List Nat) :
    applySgr pen (39 :: rest) = applySgr { pen with fg := .default } rest := by
  simp [applySgr]

theorem applySgr_bg_default (pen : Style) (rest : List Nat) :
    applySgr pen (49 :: rest) = applySgr { pen with bg := .default } rest := by
  simp [applySgr]

theorem applySgr_fg_code (pen : Style) (code n : Nat) (rest : List Nat)
    (hcode : code = 30 + n) (hlo : 30 ≤ code) (hhi : code ≤ 37) :
    applySgr pen (code :: rest) = applySgr { pen with fg := .indexed (code - 30) } rest := by
  subst hcode
  match n with
  | 0 => simp [applySgr]
  | 1 => simp [applySgr]
  | 2 => simp [applySgr]
  | 3 => simp [applySgr]
  | 4 => simp [applySgr]
  | 5 => simp [applySgr]
  | 6 => simp [applySgr]
  | 7 => simp [applySgr]
  | n + 8 =>
    omega

theorem applySgr_fg_indexed_lo (pen : Style) (n : Nat) (rest : List Nat) (h : n < 8) :
    applySgr pen ((30 + n) :: rest) = applySgr { pen with fg := .indexed n } rest := by
  have := applySgr_fg_code pen (30 + n) n rest rfl (by omega) (by omega)
  simpa using this

theorem colorOk_indexed (n : Nat) (h : colorOk (.indexed n) = true) : n < 256 := by
  simpa [colorOk] using h

theorem applySgr_fgParams (pen : Style) (color : Color) (rest : List Nat)
    (h : colorOk color = true) :
    applySgr pen (fgParams color ++ rest) = applySgr { pen with fg := color } rest := by
  cases color with
  | default =>
    simp [fgParams, colorParams, applySgr]
  | rgb r g b =>
    simp [fgParams, colorParams, applySgr]
  | indexed n =>
    have hn : n < 256 := colorOk_indexed n h
    unfold fgParams colorParams indexedParams
    by_cases h8 : n < 8
    · simp [h8]
      exact applySgr_fg_indexed_lo pen n rest h8
    · by_cases h16 : n < 16
      · simp [h8, h16]
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
        | 8 => simp [applySgr]
        | 9 => simp [applySgr]
        | 10 => simp [applySgr]
        | 11 => simp [applySgr]
        | 12 => simp [applySgr]
        | 13 => simp [applySgr]
        | 14 => simp [applySgr]
        | 15 => simp [applySgr]
        | n + 16 => omega
      · simp [h8, h16, applySgr]

theorem applySgr_bg_indexed_lo (pen : Style) (n : Nat) (rest : List Nat) (h : n < 8) :
    applySgr pen ((40 + n) :: rest) = applySgr { pen with bg := .indexed n } rest := by
  match n with
  | 0 => simp [applySgr]
  | 1 => simp [applySgr]
  | 2 => simp [applySgr]
  | 3 => simp [applySgr]
  | 4 => simp [applySgr]
  | 5 => simp [applySgr]
  | 6 => simp [applySgr]
  | 7 => simp [applySgr]
  | n + 8 => omega

theorem applySgr_bgParams (pen : Style) (color : Color) (rest : List Nat)
    (h : colorOk color = true) :
    applySgr pen (bgParams color ++ rest) = applySgr { pen with bg := color } rest := by
  cases color with
  | default =>
    simp [bgParams, colorParams, applySgr]
  | rgb r g b =>
    simp [bgParams, colorParams, applySgr]
  | indexed n =>
    have hn : n < 256 := colorOk_indexed n h
    unfold bgParams colorParams indexedParams
    by_cases h8 : n < 8
    · simp [h8]
      exact applySgr_bg_indexed_lo pen n rest h8
    · by_cases h16 : n < 16
      · simp [h8, h16]
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
        | 8 => simp [applySgr]
        | 9 => simp [applySgr]
        | 10 => simp [applySgr]
        | 11 => simp [applySgr]
        | 12 => simp [applySgr]
        | 13 => simp [applySgr]
        | 14 => simp [applySgr]
        | 15 => simp [applySgr]
        | n + 16 => omega
      · simp [h8, h16, applySgr]

theorem styleOk_attrs (style : Style) (h : styleOk style = true) : style.attrs ≤ 63 := by
  simp [styleOk, attrMask] at h
  exact of_decide_eq_true h.2

theorem styleOk_fg (style : Style) (h : styleOk style = true) : colorOk style.fg = true := by
  simp [styleOk] at h
  exact h.1.1

theorem styleOk_bg (style : Style) (h : styleOk style = true) : colorOk style.bg = true := by
  simp [styleOk] at h
  exact h.1.2

theorem attrStep_eq (src dst : Nat) (hs : src ≤ 63) (hd : dst ≤ 63) :
    applyAttrCodes (if lostAttr src dst then 0 else src)
      (addedAttrs (if lostAttr src dst then 0 else src) dst) = dst := by
  have h := attrStep_ok src dst hs hd
  unfold attrStep at h
  simpa [BEq.beq] using h

theorem applySgr_attrs_only (pen : Style) (codes : List Nat)
    (h : codes.all simpleAttr = true) :
    applySgr pen codes = { pen with attrs := applyAttrCodes pen.attrs codes } := by
  simpa [applySgr] using applySgr_attrCodes pen codes [] h

theorem beq_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  eq_of_beq h

theorem bne_eq_false {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a != b) = false) : a = b := by
  have : (a == b) = true := by
    cases hb : a == b
    · simp [bne, hb] at h
    · rfl
  exact beq_eq this

theorem apply_colors (pen dst origin : Style)
    (hfg : colorOk dst.fg = true) (hbg : colorOk dst.bg = true)
    (hattrs : pen.attrs = dst.attrs) (hpenfg : pen.fg = origin.fg) (hpenbg : pen.bg = origin.bg) :
    applySgr pen
        ((if dst.fg != origin.fg then fgParams dst.fg else []) ++
          if dst.bg != origin.bg then bgParams dst.bg else []) =
      dst := by
  by_cases hfgne : dst.fg = origin.fg
  · simp [hfgne]
    by_cases hbgne : dst.bg = origin.bg
    · simp [hbgne, applySgr]
      cases pen
      cases dst
      simp_all
    · simp [hbgne]
      have := applySgr_bgParams pen dst.bg [] hbg
      simp [applySgr] at this
      rw [this]
      cases pen
      cases dst
      simp_all
  · simp [hfgne]
    rw [applySgr_fgParams pen dst.fg _ hfg]
    by_cases hbgne : dst.bg = origin.bg
    · simp [hbgne, applySgr]
      cases pen
      cases dst
      simp_all
    · simp [hbgne]
      have := applySgr_bgParams { pen with fg := dst.fg } dst.bg [] hbg
      simp [applySgr] at this
      rw [this]
      cases pen
      cases dst
      simp_all

theorem sgrParams_sound (src dst : Style) (hs : styleOk src = true) (hd : styleOk dst = true)
    (hne : (src == dst) = false) (hnd : (dst == defaultStyle) = false) :
    applySgr src (sgrParams src dst) = dst := by
  have hattrs := attrStep_eq src.attrs dst.attrs (styleOk_attrs src hs) (styleOk_attrs dst hd)
  have hfg := styleOk_fg dst hd
  have hbg := styleOk_bg dst hd
  let reset := lostAttr src.attrs dst.attrs
  let origin := if reset then defaultStyle else src
  let head := if reset then [0] else []
  let attrs := addedAttrs origin.attrs dst.attrs
  let fg := if dst.fg != origin.fg then fgParams dst.fg else []
  let bg := if dst.bg != origin.bg then bgParams dst.bg else []
  have hparams : sgrParams src dst = head ++ attrs ++ fg ++ bg := by
    unfold sgrParams
    simp [hne, hnd, reset, origin, head, attrs, fg, bg]
  rw [hparams]
  have hsimple := addedAttrs_simple origin.attrs dst.attrs
  by_cases hr : reset = true
  · have hhead : head = [0] := by simp [head, hr]
    have horigin : origin = defaultStyle := by simp [origin, hr]
    have hattrs0 : applyAttrCodes 0 attrs = dst.attrs := by
      simp [attrs, horigin, defaultStyle]
      simpa [reset, hr] using hattrs
    rw [hhead]
    simp [List.cons_append, applySgr_reset_cons]
    have hsimple' : attrs.all simpleAttr = true := by
      simpa [attrs, horigin] using addedAttrs_simple defaultStyle.attrs dst.attrs
    unfold fg bg
    simp [horigin]
    rw [applySgr_attrCodes defaultStyle attrs _ hsimple']
    have hpen :
        { defaultStyle with attrs := applyAttrCodes defaultStyle.attrs attrs } =
          { defaultStyle with attrs := dst.attrs } := by
      simp [defaultStyle, hattrs0]
    rw [hpen]
    simpa [fg, bg, horigin] using
      apply_colors { defaultStyle with attrs := dst.attrs } dst defaultStyle hfg hbg rfl rfl rfl
  · have hr' : reset = false := by
      cases hreset : reset <;> simp_all
    have hhead : head = [] := by simp [head, hr']
    have horigin : origin = src := by simp [origin, hr']
    have hattrs0 : applyAttrCodes src.attrs attrs = dst.attrs := by
      simp [attrs, horigin]
      simpa [reset, hr'] using hattrs
    rw [hhead]
    simp
    have hsimple' : attrs.all simpleAttr = true := by
      simpa [attrs, horigin] using addedAttrs_simple src.attrs dst.attrs
    unfold fg bg
    simp [horigin]
    rw [applySgr_attrCodes src attrs _ hsimple']
    have hpen : { src with attrs := applyAttrCodes src.attrs attrs } = { src with attrs := dst.attrs } := by
      simp [hattrs0]
    rw [hpen]
    simpa [fg, bg, horigin] using
      apply_colors { src with attrs := dst.attrs } dst src hfg hbg rfl rfl rfl

theorem styleTransition_sound (src dst : Style) (hs : styleOk src = true) (hd : styleOk dst = true) :
    (if src == dst then src
      else if dst == defaultStyle then applySgr src [0]
      else applySgr src (sgrParams src dst)) = dst := by
  by_cases he : (src == dst) = true
  · have hsd : src = dst := beq_eq he
    simp [hsd]
  · have he' : (src == dst) = false := by
      cases h : src == dst <;> simp_all
    by_cases hdft : (dst == defaultStyle) = true
    · have hdd : dst = defaultStyle := beq_eq hdft
      simp [applySgr, hdd]
    · have hd' : (dst == defaultStyle) = false := by
        cases h : dst == defaultStyle <;> simp_all
      simp [he', hd']
      exact sgrParams_sound src dst hs hd he' hd'

end Hemoterm
