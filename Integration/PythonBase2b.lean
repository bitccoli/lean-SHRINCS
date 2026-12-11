import Scheme.PythonBase2b

def main (args : List String) : IO UInt32 := do
  match args with
  | widthText :: countText :: byteTexts =>
    match widthText.toNat?, countText.toNat? with
    | some width, some count =>
      if width = 0 || count = 0 then return 2
      let mut bytes : List UInt8 := []
      for raw in byteTexts do
        match raw.toNat? with
        | some byte =>
          if byte ≥ 256 then return 2
          bytes := bytes ++ [byte.toUInt8]
        | none => return 2
      IO.println (String.intercalate "," ((Shrincs.PythonBase2b.run bytes width count).map toString))
      return 0
    | _, _ => return 2
  | _ => return 2
