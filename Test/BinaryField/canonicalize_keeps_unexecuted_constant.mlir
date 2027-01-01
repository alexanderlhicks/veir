// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s -p=canonicalize --print-op-generic | veir-interpret | filecheck %s

// `canonicalize` must not change the result of a program whose `binary_field.constant` is in a
// block that the program does not run.
"builtin.module"() ({
  "func.func"() <{function_type = () -> i8, sym_name = "main"}> ({
    ^bb0:
      %seven = "arith.constant"() <{value = 7 : i8}> : () -> i8
      "func.return"(%seven) : (i8) -> ()
    ^bb1(%x : !binary_field.elem<8, 0x1b>):
      %k = "binary_field.constant"() <{"value" = 2 : i8}> : () -> !binary_field.elem<8, 0x1b>
      "cf.br"(%k) [^bb1] : (!binary_field.elem<8, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x07#8]
