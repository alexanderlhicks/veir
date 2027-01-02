// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s -p=canonicalize --print-op-generic | veir-interpret | filecheck %s
// RUN: CTREE

// `binary_field.add` and `binary_field.mul` return poison if an operand is poison, on either side.
// `binary_field.square`, `inv` and `pow` return poison on a poison operand, `pow` also with the
// exponent 0. A select on a poison condition gives the poison element. The second run checks the
// results after `canonicalize` moves the constant operand of `%s1` and `%m1` to the right.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>)}> ({
    %cond = "llvm.mlir.poison"() : () -> i1
    %a = "binary_field.constant"() <{ "value" = 0x57 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %b = "binary_field.constant"() <{ "value" = 0x83 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %p = "llvm.select"(%cond, %a, %b) : (i1, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %s0 = "binary_field.add"(%p, %a) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %s1 = "binary_field.add"(%a, %p) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %m0 = "binary_field.mul"(%p, %a) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %m1 = "binary_field.mul"(%a, %p) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %q = "binary_field.square"(%p) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %i = "binary_field.inv"(%p) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %e = "binary_field.pow"(%p) <{ "exponent" = 0 : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    "func.return"(%s0, %s1, %m0, %m1, %q, %i, %e, %a) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[poison, poison, poison, poison, poison, poison, poison, 0x57#8]
