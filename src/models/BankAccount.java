package models;

import java.util.Optional;

public class BankAccount {
    /*@ spec_public @*/ private static final int INITIAL_ACCOUNT_NUMBER = 01;
    /*@ spec_public @*/ private static int counter = INITIAL_ACCOUNT_NUMBER;
    /*@ spec_public @*/ private int accountNumber;
    /*@ spec_public @*/ private double balance;
    /*@ spec_public @*/ private String accountType;
    /*@ spec_public @*/ private String cpfClient;

    //@ public static invariant counter >= INITIAL_ACCOUNT_NUMBER;
    //@ public invariant accountNumber >= INITIAL_ACCOUNT_NUMBER && accountNumber < counter;
    //@ public invariant balance >= 0.0;
    //@ public invariant balance <= 1e10;

    //@ private normal_behavior
    //@ requires accountType != null;
    //@ requires initialBalance != null;
    //@ requires initialBalance.isPresent() ==> (Double.isFinite(initialBalance.get()) && initialBalance.get() >= 0.0 && initialBalance.get() <= 1e10);
    //@ requires cpfClient != null;
    //@ requires counter < Integer.MAX_VALUE;
    //@ assigns counter;
    //@ ensures counter == \old(counter) + 1;
    //@ ensures this.accountNumber == \old(counter);
    //@ ensures this.accountType == accountType;
    //@ ensures this.balance == (initialBalance.isPresent() ? initialBalance.get() : 0.0);
    //@ ensures this.cpfClient == cpfClient;
    private BankAccount(String accountType, Optional<Double> initialBalance, String cpfClient) {
        this.accountNumber = counter++;
        this.accountType = accountType;
        this.balance = initialBalance.orElse(0.0);
        this.cpfClient = cpfClient;
    }

    //@ public normal_behavior
    //@ requires accountType != null;
    //@ requires cpfClient != null;
    //@ requires counter < Integer.MAX_VALUE;
    //@ assigns counter;
    //@ ensures counter == \old(counter) + 1;
    //@ ensures \result != null;
    //@ ensures \result.accountNumber == \old(counter);
    //@ ensures \result.accountType == accountType;
    //@ ensures \result.balance == 0.0;
    //@ ensures \result.cpfClient == cpfClient; 
    public static BankAccount createAccount(String accountType, String cpfClient) {
        return new BankAccount(accountType, Optional.empty(), cpfClient);
    }
    
    //@ public normal_behavior
    //@ requires amount > 0;
    //@ requires Double.isFinite(amount);
    //@ requires balance + amount <= 1e10;
    //@ assignable balance;
    //@ ensures balance == \old(balance) + amount;
    //@ also
    //@ public exceptional_behavior
    //@ requires Double.isFinite(amount) && amount <= 0;
    //@ assignable \nothing;
    //@ signals_only IllegalArgumentException;
    public void deposit(double amount) {
        if (amount > 0) {
            balance += amount;
        } else {
            throw new IllegalArgumentException("Deposit amount must be positive.");
        }
    }

    //@ public normal_behavior
    //@ requires Double.isFinite(amount);
    //@ requires amount > 0 && balance >= amount;
    //@ assignable balance;
    //@ ensures balance == \old(balance) - amount;
    //@ ensures \result == true;
    //@ also
    //@ public normal_behavior
    //@ requires Double.isFinite(amount);
    //@ requires amount <= 0 || balance < amount;
    //@ assignable \nothing;
    //@ ensures balance == \old(balance);
    //@ ensures \result == false;
    public boolean withdraw(double amount) {
        if (amount > 0 && balance >= amount) {
            balance -= amount;
            return true;
        }
        return false;
    }

    //@ public normal_behavior
    //@ requires destinationAccount != null;
    //@ requires this != destinationAccount;
    //@ requires Double.isFinite(amount);
    //@ requires amount > 0 && this.balance >= amount;
    //@ requires destinationAccount.balance + amount <= 1e10;
    //@ assignable this.balance, destinationAccount.balance;
    //@ ensures this.balance == \old(this.balance) - amount;
    //@ ensures destinationAccount.balance == \old(destinationAccount.balance) + amount;
    //@ ensures \result == true;
    //@ also
    //@ public normal_behavior
    //@ requires destinationAccount != null;
    //@ requires this != destinationAccount;
    //@ requires Double.isFinite(amount);
    //@ requires amount <= 0 || this.balance < amount;
    //@ assignable \nothing;
    //@ ensures this.balance == \old(this.balance);
    //@ ensures destinationAccount.balance == \old(destinationAccount.balance);
    //@ ensures \result == false;
    public boolean transfer(BankAccount destinationAccount, double amount) {
        if (this.withdraw(amount)) {
            destinationAccount.deposit(amount);
            return true;
        }
        return false;
    }

    //@ public normal_behavior
    //@ ensures \result == accountNumber;
    //@ pure
    public int getAccountNumber() {
        return accountNumber;
    }

    //@ public normal_behavior
    //@ ensures \result == balance;
    //@ pure
    public double getBalance() {
        return balance;
    }

    //@ public normal_behavior
    //@ ensures \result == accountType;
    //@ spec_pure
    public String getAccountType() {
        return accountType;
    }

    //@ public normal_behavior
    //@ ensures \result == cpfClient;
    //@ spec_pure
    public String getCpfClient() {
        return cpfClient;
    }
}
