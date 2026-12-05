package models;

public class Client {
    /*@ spec_public @*/ private String name;
    /*@ spec_public @*/ private String cpf;
    /*@ spec_public @*/ private String password;
    /*@ spec_public @*/ private boolean isLogged = false;

    //@ private normal_behavior
    //@ requires name != null;
    //@ requires cpf != null;
    //@ requires password != null;
    //@ ensures this.name == name;
    //@ ensures this.cpf == cpf;
    //@ ensures this.password == password;
    //@ pure
    private Client(String name, String cpf, String password) {
        this.name = name;
        this.cpf = cpf;
        this.password = password;
    }

    //@ public normal_behavior
    //@ requires name != null;
    //@ requires cpf != null;
    //@ requires password != null;
    //@ ensures \result != null;
    //@ ensures \result.name == name;
    //@ ensures \result.cpf == cpf;
    //@ ensures \result.password == password;
    //@ pure
    public static Client createClient(String name, String cpf, String password) {
        return new Client(name, cpf, password);
    }

    //@ public normal_behavior
    //@ ensures \result == name;
    //@ spec_pure
    public String getName() {
        return name;
    }

    //@ public normal_behavior
    //@ ensures \result == cpf;
    //@ spec_pure
    public String getCpf() {
        return cpf;
    }

    //@ public normal_behavior
    //@ requires password != null;
    //@ ensures \result == this.password.equals(password);
    //@ pure
    public boolean validatePassword(String password) {
        return this.password.equals(password);
    }
}
