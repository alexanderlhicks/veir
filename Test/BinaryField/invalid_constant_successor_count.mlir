// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.constant: Expected 0 successor(s)
"builtin.module"() ({
  "func.func"() <{sym_name = "test", function_type = () -> ()}> ({
  ^entry():
    %0 = "binary_field.constant"() [^exit] <{"value" = 1 : i8}> : () -> !binary_field.elem<8, 0x1b>
  ^exit():
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
