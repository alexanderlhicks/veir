// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.add: Expected 0 successor(s)
"builtin.module"() ({
  "func.func"() <{sym_name = "test", function_type = (!binary_field.elem<8, 0x1b>) -> ()}> ({
  ^entry(%a : !binary_field.elem<8, 0x1b>):
    %0 = "binary_field.add"(%a, %a) [^exit] : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
  ^exit():
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
